(in-package #:snowgrave)

;;; Resolve owned calls, method cells, and physical slots before compilation.

(defvar *direct-forward-args* nil)
(defvar *direct-forward-facts* nil)
(defvar *inlining-stack* nil)
(defvar *owned-call-stack* nil)
(defvar *specialize-depth* 0)

(defun unboxed-return-type-p (type)
  "True when TYPE is a non-fixnum machine scalar that boxes across an out-of-line DEFUN return."
  (and type (not (eq type t)) (not (subtypep type nil))
       (not (subtypep type 'fixnum))
       (or (subtypep type '(unsigned-byte 64))
           (subtypep type '(signed-byte 64))
           (subtypep type 'double-float)
           (subtypep type 'single-float))))

(defun form-node-count (form &optional (limit 250))
  "Count cons nodes in FORM, stopping as soon as the count exceeds LIMIT."
  (let ((count 0))
    (labels ((walk (node)
               (when (and (consp node) (<= count limit))
                 (incf count)
                 (unless (member (first node) '(quote load-time-value))
                   (walk (first node))
                   (walk (rest node))))))
      (walk form))
    count))

(defun array-element-type-from-type (type)
  "Extract the concrete element type from a declared array/bit-vector type specifier, or NIL."
  (cond
    ((member type '(simple-bit-vector bit-vector)) 'bit)
    ((and (consp type) (member (first type) '(simple-bit-vector bit-vector))) 'bit)
    ((and (consp type) (member (first type) '(simple-array array)) (consp (rest type)))
     (let ((elem (second type)))
       (when (and elem (not (eq elem '*)) (not (eq elem t)))
         elem)))
    (t nil)))

(defun specialize-owned-call (configuration name arguments facts)
  (when (some (lambda (fact)
                (let ((callable (fact-callable fact)))
                  (and callable (not (function-name-p callable))
                       (not (downward-closure-fact-p fact)))))
              facts)
    (unsupported :configuration-indirect-call "A lexical closure needs explicit capture conversion before crossing an owned helper."))
  (when (some #'downward-closure-fact-p facts)
    (let ((definition (configuration-function-source configuration name)))
      (unless definition (unsupported :configuration-source "Missing owned source for ~S." name))
      (when (authored-load-time-value-p (cddr definition))
        (unsupported :configuration-form "Authored LOAD-TIME-VALUE needs explicit cold realization."))
      (return-from specialize-owned-call
        (specialize-downward-closure-call configuration name (cddr definition)
                                          arguments facts (make-lexical-facts)
                                          (if (consp name) (second name) name)))))
  (let ((plan (configuration-plan configuration)))
    (when (or (member name (unit-plan-accessor-functions plan) :test #'equal)
              (and (> *specialize-depth* 0)
                   (member name (unit-plan-inline-functions plan) :test #'equal)
                   (not (member name *inlining-stack* :test #'equal))))
      ;; Expand stock accessors and authored (DECLAIM (INLINE ...)) helpers at
      ;; the call site so numeric/u64 values stay unboxed and facts flow across.
      (let ((definition (configuration-function-source configuration name)))
        (when definition
          (return-from specialize-owned-call
            (let ((*inlining-stack* (cons name *inlining-stack*)))
              (specialize-lambda-call configuration (cddr definition) arguments facts
                                      (make-lexical-facts)
                                      (if (consp name) (second name) name))))))))
  (when (>= (count name *owned-call-stack* :test #'equal) 8)
    (setf facts (mapcar (lambda (fact)
                          (if (and (fact-known fact) (numberp (fact-value fact)))
                              (make-fact :type (if (typep (fact-value fact) 'fixnum) 'fixnum (type-of (fact-value fact))))
                              fact))
                        facts)))
  (let* ((key (list name (mapcar (lambda (fact) (fact-key configuration fact)) facts)))
         (table (configuration-specializations configuration))
         (existing (gethash key table)))
    (when existing
      (setf (specialization-referenced existing) t)
      (return-from specialize-owned-call
        (values (cons (specialization-name existing) arguments)
                (or (specialization-fact existing) (make-fact)))))
    (let* ((definition (configuration-function-source configuration name))
           (target (intern (format nil "~A.~D" (if (consp name) (symbol-name (second name)) (symbol-name name))
                                   (hash-table-count table))
                           (symbol-package (configuration-entry configuration))))
           (parameters (loop repeat (length arguments) collect (gensym "INPUT")))
           (item (make-specialization :name target)))
      (unless definition (unsupported :configuration-source "Missing owned source for ~S." name))
      ;; Generated component/role captures are introduced later. Authored
      ;; load-time code must not bypass configured call and escape auditing.
      (when (authored-load-time-value-p (cddr definition))
        (unsupported :configuration-form "Authored LOAD-TIME-VALUE needs explicit cold realization."))
      ;; Publish the recursive name before walking its body. Recursion uses a
      ;; conservative result fact; it does not run a field/state fixed point.
      (setf (gethash key table) item)
      (multiple-value-bind (body fact)
          (let ((*direct-forward-args* parameters)
                (*direct-forward-facts* facts)
                (*block-return-facts* nil)
                (*owned-call-stack* (cons name *owned-call-stack*))
                (*specialize-depth* (1+ *specialize-depth*)))
            (specialize-lambda-call configuration (cddr definition) parameters facts (make-lexical-facts)
                                    (if (consp name) (second name) name)))
        (when (and (fact-callable fact) (not (function-name-p (fact-callable fact))))
          (unsupported :configuration-indirect-call "An escaping lexical closure needs explicit capture conversion."))
        (let ((types (loop for parameter in parameters for value in facts
                           unless (member (fact-type value) '(t nil))
                             collect `(type ,(fact-type value) ,parameter))))
          ;; Small, non-recursive helpers returning an unboxed 64-bit integer or
          ;; float would box on every out-of-line return; expand them inline.
          (when (and (> *specialize-depth* 0)
                     (not (specialization-referenced item))
                     (unboxed-return-type-p (fact-type fact))
                     (<= (form-node-count body 250) 250))
            (remhash key table)
            (return-from specialize-owned-call
              (values `(let ,(mapcar #'list parameters arguments)
                         ,@(when (or parameters types)
                             (list `(declare ,@(when parameters `((ignorable ,@parameters)))
                                             ,@types)))
                         ,body)
                      fact)))
          (setf (specialization-fact item) fact
                (specialization-source item)
                `(defun ,target ,parameters
                   ,@(when types (list (cons 'declare types)))
                   ,body))
          (push item (configuration-emitted configuration))
          (values (cons target arguments) fact))))))

(defun configured-axis-indices (axis type &optional exact-struct-type)
  ;; Fast path for exact closed records and leaf structs: avoid O(N^2) negated
  ;; SUBTYPEP unions across large class/struct hierarchies.
  (flet ((exact-cut-index (sym)
           (when (symbolp sym)
             (position-if (lambda (cut)
                            (and (member (dispatch-domain-kind cut) '(:record :struct))
                                 (eq (dispatch-domain-type cut) sym)))
                          axis)))
         (leaf-cut-index (sym)
           (when (symbolp sym)
             (position-if (lambda (cut)
                            (and (or (eq (dispatch-domain-kind cut) :record)
                                     (and (eq (dispatch-domain-kind cut) :struct)
                                          (null (dispatch-domain-excluded cut))))
                                 (eq (dispatch-domain-type cut) sym)))
                          axis))))
    (when exact-struct-type
      (let ((exact (exact-cut-index exact-struct-type)))
        (when exact
          (return-from configured-axis-indices (list exact))))
      ;; An exact structure-object not named on this axis cannot match any
      ;; built-in :NATIVE cut; it goes straight to :ANY or :OTHER.
      (let ((fallback (position-if (lambda (cut)
                                     (member (dispatch-domain-kind cut) '(:any :other)))
                                   axis)))
        (when fallback
          (return-from configured-axis-indices (list fallback)))))
    (let ((exact (leaf-cut-index type)))
      (when exact
        (return-from configured-axis-indices (list exact))))
    (when (and (consp type) (eq (first type) 'or) (rest type))
      (let ((positions (mapcar #'leaf-cut-index (rest type))))
        (when (every #'integerp positions)
          (return-from configured-axis-indices
            (sort (remove-duplicates positions) #'<))))))
  (let ((excluded nil) (result nil))
    (loop for cut in axis for index from 0
          for kind = (dispatch-domain-kind cut)
          for expected = (dispatch-domain-type cut)
          do (cond
               ((eq kind :record)
                (unless (subtypep `(and ,type ,expected) nil) (push index result))
                (push expected excluded))
               ((eq kind :struct)
                (let ((domain (if (dispatch-domain-excluded cut)
                                  `(and ,expected (not (or ,@(dispatch-domain-excluded cut))))
                                  expected)))
                  (unless (subtypep `(and ,type ,domain) nil) (push index result))
                  (push expected excluded)))
               (t
                (let ((domain (if (member kind '(:any :other)) `(not (or ,@excluded))
                                  `(and ,expected (not (or ,@excluded))))))
                  (unless (subtypep `(and ,type ,domain) nil) (push index result))
                  (unless (member kind '(:any :other)) (push expected excluded))))))
    (nreverse result)))

(defun specialize-generic-call (configuration plan arguments facts environment)
  (let* ((required (generic-plan-required plan)) (supplied (- (length arguments) required))
         (indices '(0)))
    (cond
      ((generic-plan-variable-tail plan)
       (when (< supplied 0)
         (unsupported :configuration-arity "Too few arguments for configured generic ~S." (generic-plan-source plan)))
       (loop for axis in (generic-plan-axes plan) for fact in facts
             for exact = (when (and (fact-known fact) (typep (fact-value fact) 'structure-object))
                           (type-of (fact-value fact)))
             do (setf indices (loop for prefix in indices append
                               (loop for coordinate in (configured-axis-indices axis (fact-type fact) exact)
                                     collect (+ (* prefix (length axis)) coordinate)))))
       (let* ((clauses (remove-duplicates
                        (mapcar (lambda (index)
                                  (find-if (lambda (clause) (member index (generic-clause-indices clause)))
                                           (generic-plan-clauses plan)))
                                indices)))
              (clause (first clauses)))
         (unless (and clause (= (length clauses) 1))
           (unsupported :configuration-dispatch "Unresolved method selection for ~S with ~S."
                        (generic-plan-source plan) (mapcar #'fact-type facts)))
         (unless (generic-clause-direct-body clause)
           (unsupported :configuration-variable-tail "Configured generic ~S needs a bounded argument prefix."
                        (generic-plan-source plan)))
         (let ((temporaries (loop repeat (length arguments) collect (gensym "ACTUAL"))))
           (multiple-value-bind (body fact)
               (let ((*direct-forward-args* temporaries)
                     (*direct-forward-facts* facts))
                 (specialize-form configuration
                                  (canonical-source (cons 'progn (generic-clause-direct-body clause)))
                                  environment))
             (values `(let ,(mapcar #'list temporaries arguments)
                        ,@(when temporaries `((declare (ignorable ,@temporaries))))
                        ,body)
                     fact)))))
      (t
       (unless (<= 0 supplied (generic-plan-optional plan))
         (unsupported :configuration-variable-tail "Configured generic ~S needs a bounded argument prefix." (generic-plan-source plan)))
       (loop for axis in (generic-plan-axes plan) for fact in facts
             for exact = (when (and (fact-known fact) (typep (fact-value fact) 'structure-object))
                           (type-of (fact-value fact)))
             do (setf indices (loop for prefix in indices append
                               (loop for coordinate in (configured-axis-indices axis (fact-type fact) exact)
                                     collect (+ (* prefix (length axis)) coordinate)))))
       (let* ((clauses (remove-duplicates
                        (mapcar (lambda (index)
                                  (find-if (lambda (clause) (member index (generic-clause-indices clause))) (generic-plan-clauses plan))) indices)))
              (clause (first clauses)))
         (unless (and clause (= (length clauses) 1))
           (unsupported :configuration-dispatch "Unresolved method selection for ~S with ~S."
                        (generic-plan-source plan) (mapcar #'fact-type facts)))
         (specialize-lambda-call
          configuration
          (list (append (generic-plan-arguments plan)
                        (when (generic-plan-optional-count plan) (list (generic-plan-optional-count plan)))
                        (list (generic-plan-overflow plan)))
                (canonical-source (cons 'progn (generic-clause-body clause))))
          (append arguments (make-list (- (+ required (generic-plan-optional plan)) (length arguments)))
                  (when (generic-plan-optional-count plan) (list supplied)) (list nil))
          (append facts (loop repeat (- (+ required (generic-plan-optional plan)) (length facts)) collect (literal-fact nil))
                  (when (generic-plan-optional-count plan) (list (literal-fact supplied))) (list (literal-fact nil)))
          environment))))))

(defun resolve-slot-role-rows (configuration field row receiver operation)
  "Resolve applicable role rows for FIELD on RECEIVER.
Returns (VALUES ROWS MODE) where MODE is :EXPLICIT, :INFERRED-KNOWN, :INFERRED-VECTOR, or NIL."
  (let ((explicit (gethash field (configuration-fields configuration))))
    (when explicit
      (cond ((fact-known receiver)
             (let ((match (assoc (fact-value receiver) explicit :test #'eq)))
               (return-from resolve-slot-role-rows
                 (values (if match (list match) explicit) :explicit))))
            ((fact-role-values receiver)
             (let ((matches (loop for owner in (fact-role-values receiver)
                                  for match = (assoc owner explicit :test #'eq)
                                  when match collect match)))
               (return-from resolve-slot-role-rows
                 (values (if (= (length matches) (length (fact-role-values receiver)))
                             matches
                             explicit)
                         :explicit))))
            (t
             (return-from resolve-slot-role-rows (values explicit :explicit))))))
  (let ((inferred (and (configuration-inferred-fields configuration)
                       (gethash field (configuration-inferred-fields configuration)))))
    (unless inferred
      (return-from resolve-slot-role-rows (values nil nil)))
    (cond
      ((fact-known receiver)
       (let ((match (assoc (fact-value receiver) inferred :test #'eq)))
         (if match
             (values (list match) :inferred-known)
             (values nil nil))))
      ((fact-role-values receiver)
       (let* ((owners (remove-if-not (slot-case-predicate row) (fact-role-values receiver)))
              (matches (loop for owner in owners
                             for match = (assoc owner inferred :test #'eq)
                             when match collect match)))
         (if (and owners (= (length matches) (length owners)))
             (values matches :inferred-known)
             (values nil nil))))
      ((and (eq operation :read) (fact-vector-role-values receiver))
       (let* ((owners (remove-if-not (slot-case-predicate row) (fact-vector-role-values receiver)))
              (matches (loop for owner in owners
                             for match = (assoc owner inferred :test #'eq)
                             when match collect match)))
         (if (and owners (= (length matches) (length owners)))
             (let* ((vals (remove-duplicates (loop for m in matches append (copy-list (cdr m)))))
                    (types (remove-duplicates (mapcar #'generalized-role-type vals) :test #'equal)))
               ;; Never constrain an all-NIL optional slot from vector elements; non-NIL
               ;; immutable slots on explicit :ROLES component vectors get a fail-closed
               ;; runtime bound+type check in CONFIGURED-SLOT-BODY.
               (if (equal types '(null))
                   (values nil nil)
                   (values matches :inferred-vector)))
             (values nil nil))))
      (t (values nil nil)))))

(defun specialize-slot-call (configuration plan arguments facts environment)
  (let* ((object-index (if (eq (slot-plan-operation plan) :write) 1 0))
         (type (fact-type (nth object-index facts)))
         (cases (slot-plan-cases plan))
         (row (find-if (lambda (row) (subtypep type (slot-case-type row))) cases))
         (unique (and (null row) (= (length cases) 1))))
    (unless (or row unique)
      (unsupported :configuration-dispatch "Unresolved physical slot ~S on ~S." (slot-plan-slot plan) type))
    (setf row (or row (first cases)))
    ;; Raw operations still depend on future publications of this field.
    ;; This includes mutations inside any materialized effective-method body.
    (when (eq (slot-plan-operation plan) :write)
      (audit-callable-transfer configuration (first facts) 'slot-write))
    (when (member (slot-plan-operation plan) '(:write :unbind))
      (record-configuration-mutation configuration (slot-case-field row) (nth object-index facts)))
    (let* ((receiver (nth object-index facts))
           (bound-acc (slot-case-bound-accessor row))
           (bound-proven-p
             (and (slot-case-never-unbound-p row)
                  (or (null bound-acc)
                      (and (fact-known receiver)
                           (funcall (slot-case-predicate row) (fact-value receiver))
                           (logbitp (slot-case-index row)
                                    (funcall bound-acc (fact-value receiver))))
                      (and (fact-role-values receiver)
                           (every (lambda (inst)
                                    (and (funcall (slot-case-predicate row) inst)
                                         (logbitp (slot-case-index row)
                                                  (funcall bound-acc inst))))
                                  (fact-role-values receiver)))))))
      (multiple-value-bind (roles role-mode)
          (resolve-slot-role-rows configuration (slot-case-field row) row receiver
                                  (slot-plan-operation plan))
        (let* ((body (configured-slot-body configuration plan row roles role-mode
                                           (fact-value receiver) (fact-known receiver)
                                           bound-proven-p))
               (values (remove-duplicates (loop for r in roles append (copy-list (cdr r)))))
               (result (case (slot-plan-operation plan)
                         (:read (cond ((null roles)
                                       (let ((type (cond ((not (eq (slot-case-value-type row) t))
                                                          (slot-case-value-type row))
                                                         ((and bound-proven-p
                                                               (not (eq (slot-case-declared-type row) t)))
                                                          (slot-case-declared-type row))
                                                         (t t))))
                                         (make-fact :type type)))
                                      ((eq role-mode :inferred-vector)
                                       (let ((types (remove-duplicates
                                                     (mapcar #'generalized-role-type values)
                                                     :test #'equal)))
                                         (make-fact :type (if (null (rest types)) (first types) (cons 'or types))
                                                    :vector-role-values (remove nil values))))
                                      ;; A singleton role is an identity guarantee,
                                      ;; unlike an ordinary mutable field's value.
                                      ((null (rest values)) (literal-fact (first values)))
                                      (t (let ((types (remove-duplicates
                                                       (mapcar #'generalized-role-type values)
                                                       :test #'equal)))
                                           (make-fact :type (if (null (rest types)) (first types) (cons 'or types))
                                                      :role-values values)))))
                         (:write (first facts))
                         (:unbind (nth object-index facts))
                         (otherwise (make-fact :type 'boolean)))))
          (when unique
            (setf body `(if (,(slot-case-predicate row) ,(slot-plan-object plan)) ,body
                           (,(slot-plan-invalid plan) ,(slot-plan-object plan) ',(slot-plan-slot plan)))))
          (values (specialize-lambda-call configuration (list (slot-plan-arguments plan) (canonical-source body)) arguments facts environment)
                  result))))))

(defun specialize-record-typep-call (configuration name arguments facts)
  (let* ((plan (configuration-plan configuration))
         (arity (length facts))
         (env-nil-p (or (= arity 2)
                        (and (= arity 3)
                             (fact-known (third facts))
                             (null (fact-value (third facts)))))))
    (when (and env-nil-p (fact-known (second facts)) (symbolp (fact-value (second facts))))
      (let* ((target-class (fact-value (second facts)))
             (matching (loop for layout in (unit-plan-layouts plan)
                             when (member target-class (class-description-cpl layout) :test #'eq)
                               collect layout)))
        (when matching
          (let* ((union-type (if (rest matching)
                                 (cons 'or (mapcar #'class-description-type matching))
                                 (class-description-type (first matching))))
                 (obj-type (fact-type (first facts))))
            (cond
              ((and (not (subtypep obj-type nil)) (subtypep obj-type union-type))
               (return-from specialize-record-typep-call
                 (values `(progn ,@arguments t) (literal-fact t))))
              ((and (not (subtypep obj-type nil)) (subtypep `(and ,obj-type ,union-type) nil))
               (return-from specialize-record-typep-call
                 (values `(progn ,@arguments nil) (literal-fact nil))))
              (t
               (let ((val (gensym "TYPE-VALUE")))
                 (return-from specialize-record-typep-call
                   (values `(let ((,val ,(first arguments)))
                              ,@(rest arguments)
                              (or ,@(mapcar (lambda (l) `(,(class-description-predicate l) ,val))
                                            matching)))
                           (make-fact :type 'boolean))))))))))
    (audit-native-callbacks configuration name arguments facts)
    (values (cons name arguments) (make-fact :type 'boolean))))

(defparameter *cl-type-predicates*
  '((functionp . function) (consp . cons) (symbolp . symbol)
    (integerp . integer) (numberp . number) (vectorp . vector)
    (simple-vector-p . simple-vector) (stringp . string) (listp . list)
    (characterp . character) (bit-vector-p . bit-vector)
    (simple-bit-vector-p . simple-bit-vector) (arrayp . array)))

(defun specialize-native-call (configuration name arguments facts)
  (audit-native-callbacks configuration name arguments facts)
  (let* ((plan (configuration-plan configuration))
         (unary (and (symbolp name) (= (length facts) 1)))
         (layout (when unary
                   (find name (unit-plan-layouts plan)
                         :key #'class-description-predicate :test #'eq)))
         (struct-pred (when (and unary (not layout))
                        (assoc name (unit-plan-struct-predicates plan) :test #'eq)))
         (rec-type (cond (layout (class-description-type layout))
                         (struct-pred (cdr struct-pred))))
         (cl-pred (when (and unary (not rec-type))
                    (cdr (assoc name *cl-type-predicates* :test #'eq)))))
    (when rec-type
      (let ((arg-type (fact-type (first facts))))
        (unless (eq arg-type t)
          (cond ((multiple-value-bind (sub certain) (ignore-errors (subtypep arg-type rec-type))
                   (and certain sub))
                 (return-from specialize-native-call
                   (values `(progn ,@arguments t) (literal-fact t))))
                ((multiple-value-bind (disjoint certain) (ignore-errors (subtypep `(and ,arg-type ,rec-type) nil))
                   (and certain disjoint))
                 (return-from specialize-native-call
                   (values `(progn ,@arguments nil) (literal-fact nil))))))))
    (when cl-pred
      (let ((arg-type (fact-type (first facts))))
        (cond ((and (not (subtypep arg-type nil)) (subtypep arg-type cl-pred))
               (return-from specialize-native-call
                 (values `(progn ,@arguments t) (literal-fact t))))
              ((and (not (subtypep arg-type nil))
                    (subtypep `(and ,arg-type ,cl-pred) nil))
               (return-from specialize-native-call
                 (values `(progn ,@arguments nil) (literal-fact nil)))))))
    (when (and (eq name 'typep) (= (length facts) 2) (fact-known (second facts)))
      (let ((arg-type (fact-type (first facts)))
            (target (fact-value (second facts))))
        (unless (or (eq arg-type t) (not (typep target '(or symbol cons))))
          (cond ((multiple-value-bind (sub certain) (ignore-errors (subtypep arg-type target))
                   (and certain sub))
                 (return-from specialize-native-call
                   (values `(progn ,@arguments t) (literal-fact t))))
                ((multiple-value-bind (disjoint certain)
                     (ignore-errors (subtypep `(and ,arg-type ,target) nil))
                   (and certain disjoint))
                 (return-from specialize-native-call
                   (values `(progn ,@arguments nil) (literal-fact nil))))))))
    (when (and (eq name 'symbol-value) (= (length facts) 1) (fact-known (first facts)))
      (let ((sym (fact-value (first facts))))
        (when (and (symbolp sym) (constantp sym) (boundp sym))
          (let ((val (symbol-value sym)))
            (return-from specialize-native-call
              (values (cond ((or (numberp val) (characterp val) (keywordp val) (member val '(t nil)))
                             val)
                            ((symbolp val) `',val)
                            (t (configured-value configuration val)))
                      (literal-fact val)))))))
    (when (and (eq name 'length) (= (length facts) 1) (fact-known (first facts)))
      (let ((seq (fact-value (first facts))))
        (when (and (vectorp seq) (not (adjustable-array-p seq)) (not (array-has-fill-pointer-p seq)))
          (let ((len (length seq)))
            (return-from specialize-native-call
              (values `(progn ,@arguments ,len) (literal-fact len)))))))
    (when (and (member name '(svref aref)) (= (length facts) 2)
               (fact-known (first facts)) (simple-vector-p (fact-value (first facts))))
      (let* ((vec (fact-value (first facts)))
             (elem-types (gethash vec (configuration-vector-roles configuration))))
        (when elem-types
          (let ((non-null-types (remove 'null elem-types)))
            (when (and (> (length non-null-types) 1)
                       (fact-known (second facts))
                       (integerp (fact-value (second facts)))
                       (<= 0 (fact-value (second facts)) (1- (length vec))))
              (let* ((val (svref vec (fact-value (second facts))))
                     (elem (gensym "ROLE-ELEM"))
                     (vtype (if (null val) 'null (type-of val))))
                (return-from specialize-native-call
                  (values `(let ((,elem (,name ,@arguments)))
                             (unless (eq ,elem ,(if (or (null val) (eq val t) (symbolp val) (numberp val))
                                                    `',val
                                                    (configured-value configuration val)))
                               (error "Sealed heterogeneous component vector element changed."))
                             (the ,vtype ,elem))
                          (literal-fact val))))))
          (let ((elem (gensym "ROLE-ELEM"))
                (result-type (if (null (rest elem-types)) (first elem-types) `(or ,@elem-types)))
                (elem-instances (remove nil (remove-duplicates (coerce vec 'list) :test #'eq))))
            (return-from specialize-native-call
              (values `(let ((,elem (,name ,@arguments)))
                         (unless ,(role-type-check-form configuration elem elem-types)
                           (error "Component vector element is outside sealed component types."))
                         (the ,result-type ,elem))
                      (make-fact :type result-type :vector-role-values elem-instances)))))))
    (when (and (member name '(= /= < <= > >= + - 1+ 1-))
               (consp facts)
               (every (lambda (f) (and (fact-known f) (integerp (fact-value f)))) facts))
      (let ((val (apply (fdefinition name) (mapcar #'fact-value facts))))
        (return-from specialize-native-call
          (values `(progn ,@arguments ,(if (or (numberp val) (member val '(t nil))) val `',val))
                  (literal-fact val)))))
    (values (if (consp name) `(funcall #',name ,@arguments) (cons name arguments))
            (cond ((eq name 'values)
                   (if (null facts)
                       (make-fact :type 'null :value nil :known t :values-facts :zero)
                       (let ((primary (copy-immutable-fact (first facts))))
                         (setf (fact-owned-callable primary) (not (null (some #'fact-owned-callable facts)))
                               (fact-values-facts primary) (mapcar #'copy-immutable-fact facts))
                         primary)))
                  ((eq name 'identity) (or (first facts) (make-fact)))
                  (rec-type (make-fact :type 'boolean))
                  (cl-pred (make-fact :type 'boolean))
                  ((and (member name '(eq eql not null)) (every #'fact-known facts))
                   (literal-fact (apply (fdefinition name) (mapcar #'fact-value facts))))
                  ((member name '(eq eql not null typep)) (make-fact :type 'boolean))
                  ((member name '(sbit bit)) (make-fact :type 'bit))
                  ((and (eq name 'aref) (consp facts))
                   (let ((elem (array-element-type-from-type (fact-type (first facts)))))
                     (if elem (make-fact :type elem) (make-fact))))
                  (t (make-fact))))))

(defun specialize-known-call (configuration name arguments facts environment)
  (let* ((environment (or environment (make-lexical-facts)))
         (plan (configuration-plan configuration))
         (local (cdr (assoc name (env-functions environment) :test #'equal)))
         (generic (find name (unit-plan-generics plan) :key #'generic-plan-name :test #'equal))
         (slot (find name (unit-plan-slots plan) :key #'slot-plan-name :test #'equal)))
    (cond (local (specialize-local-call configuration local arguments facts))
          (generic (specialize-generic-call configuration generic arguments facts environment))
          (slot (specialize-slot-call configuration slot arguments facts environment))
          ((and (unit-plan-record-typep-op plan)
                (eq name (unit-plan-record-typep-op plan)))
           (specialize-record-typep-call configuration name arguments facts))
          ((member name (unit-plan-construction-functions plan) :test #'equal)
           (unsupported :configuration-allocation "Configured entry reaches component construction ~S." name))
          ((and (gethash name (configuration-functions configuration))
                (not (member name (unit-plan-slow-paths plan) :test #'equal)))
           (specialize-owned-call configuration name arguments facts))
          (t (specialize-native-call configuration name arguments facts)))))

(defun audit-native-callbacks (configuration name arguments facts)
  (dolist (fact facts)
    (audit-callable-transfer configuration fact name))
  (labels ((check (position)
             (let ((callee (fact-callable (nth position facts))))
               (unless (and callee (function-name-p callee)
                            (not (gethash callee (configuration-functions configuration))))
                 (unsupported :configuration-indirect-call "Unresolved callback to ~S." name)))))
    (dolist (position (rest (assoc name *callback-arguments*))) (check position))
    (let ((start (cdr (assoc name *callback-keywords*))))
      (when start
        (loop for position from start below (length arguments) by 2
              for key = (nth position facts)
              do (unless (fact-known key)
                   (unsupported :configuration-indirect-call "Computed callback keyword for ~S." name))
                 (when (member (fact-value key) '(:key :test :test-not))
                   (unless (and (eq (fact-value (nth (1+ position) facts)) nil)
                                (fact-known (nth (1+ position) facts)))
                     (check (1+ position)))))))))
