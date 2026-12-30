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

(defun record-type-predicate-form (configuration type var)
  (let ((layout (find type (unit-plan-layouts (configuration-plan configuration))
                      :key #'class-description-type :test #'eq)))
    (cond (layout `(,(class-description-predicate layout) ,var))
          ((eq type 'null) `(null ,var))
          ((eq type t) t)
          (t `(typep ,var ',type)))))

(defun dispatch-cut-predicate-form (configuration cut var)
  (let ((kind (dispatch-domain-kind cut))
        (expected (dispatch-domain-type cut)))
    (cond ((eq kind :record) (record-type-predicate-form configuration expected var))
          ((member kind '(:struct :native))
           (let ((base (if (eq expected 'null) `(null ,var) `(typep ,var ',expected))))
             (if (dispatch-domain-excluded cut)
                 `(and ,base
                       ,@(mapcar (lambda (ex) `(not (typep ,var ',ex)))
                                 (dispatch-domain-excluded cut)))
                 base)))
          ((member kind '(:any :other)) t)
          ((eq expected 'null) `(null ,var))
          (t `(typep ,var ',expected)))))

(defun fact-candidate-concrete-types (configuration fact &optional axis)
  "Return concrete closed record types observed or reachable for FACT, filtered by FACT-TYPE and AXIS."
  (let ((ftype (fact-type fact)))
    (flet ((compatible-p (ty)
             (multiple-value-bind (disjoint certain)
                 (ignore-errors (subtypep `(and ,ftype ,ty) nil))
               (not (and certain disjoint))))
           (axis-record-p (ty)
             (or (null axis)
                 (some (lambda (cut)
                         (and (eq (dispatch-domain-kind cut) :record)
                              (eq (dispatch-domain-type cut) ty)))
                       axis))))
      (let ((obs (remove-if-not #'compatible-p (fact-observed-types fact))))
        (when obs
          (return-from fact-candidate-concrete-types obs)))
      (let ((reach (remove-if-not (lambda (ty) (and (compatible-p ty) (axis-record-p ty)))
                                  (configuration-reachable-classes configuration))))
        (when reach
          (return-from fact-candidate-concrete-types reach)))
      nil)))

(defun fact-narrowed-to-type (fact new-type)
  (let ((next (copy-immutable-fact fact)))
    (setf (fact-type next) new-type
          (fact-known next) nil
          (fact-value next) nil
          (fact-role-values next) nil
          (fact-observed-types next) nil)
    next))

(defun generic-cold-fallback-form (configuration plan arguments facts)
  "Emit a sound cold fallback for PLAN. If any argument carries a downward closure
(whose runtime placeholder is NIL), fail cleanly instead of passing NIL to an
unspecialized generic; otherwise audit escaping callables and call PLAN."
  (if (some #'downward-closure-fact-p facts)
      `(error "Configured generic ~S received an unspecialized runtime argument type."
              ',(generic-plan-source plan))
      (progn
        (dolist (f facts)
          (audit-callable-transfer configuration f (generic-plan-source plan)))
        (let ((gname (generic-plan-name plan)))
          (if (consp gname) `(funcall #',gname ,@arguments) `(,gname ,@arguments))))))

(defun specialize-generic-call (configuration plan arguments facts environment)
  (let* ((required (generic-plan-required plan)) (supplied (- (length arguments) required))
         (variable-tail (generic-plan-variable-tail plan))
         (axes (generic-plan-axes plan))
         (axis-coords nil)
         (indices '(0)))
    (if variable-tail
        (when (< supplied 0)
          (unsupported :configuration-arity "Too few arguments for configured generic ~S." (generic-plan-source plan)))
        (unless (<= 0 supplied (generic-plan-optional plan))
          (unsupported :configuration-variable-tail "Configured generic ~S needs a bounded argument prefix." (generic-plan-source plan))))
    (loop for axis in axes for fact in facts
          for exact = (when (and (fact-known fact) (typep (fact-value fact) 'structure-object))
                        (type-of (fact-value fact)))
          for coords = (configured-axis-indices axis (fact-type fact) exact)
          do (push coords axis-coords)
             (setf indices (loop for prefix in indices append
                             (loop for coordinate in coords
                                   collect (+ (* prefix (length axis)) coordinate)))))
    (setf axis-coords (nreverse axis-coords))
    (let* ((clauses (remove-duplicates
                     (mapcar (lambda (index)
                               (find-if (lambda (clause) (member index (generic-clause-indices clause)))
                                        (generic-plan-clauses plan)))
                             indices)))
           (clause (first clauses)))
      ;; Statically proved no-applicable-method: delegate to closed generic's error path.
      (when (every #'null clauses)
        (return-from specialize-generic-call
          (values (generic-cold-fallback-form configuration plan arguments facts)
                  (make-fact))))
      (when (and clause (= (length clauses) 1))
        (return-from specialize-generic-call
          (if variable-tail
              (progn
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
                            fact))))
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
               environment))))
      ;; Multi-clause resolution: split on the first ambiguous axis using observed/reachable
      ;; concrete types (with cold fallback) or exhaustive inline decision tree (<= 8 cuts).
      (let ((split-pos (position-if (lambda (coords) (> (length coords) 1)) axis-coords)))
        (when split-pos
          (let* ((axis (nth split-pos axes))
                 (coords (nth split-pos axis-coords))
                 (split-fact (nth split-pos facts))
                 (cands (fact-candidate-concrete-types configuration split-fact axis))
                 (temporaries (loop repeat (length arguments) collect (gensym "ARG")))
                 (temp-var (nth split-pos temporaries)))
            (flet ((specialize-for-type (ty)
                     (let ((sub-facts (copy-list facts)))
                       (setf (nth split-pos sub-facts) (fact-narrowed-to-type split-fact ty))
                       (specialize-generic-call configuration plan temporaries sub-facts environment))))
              ;; 1. Observed / reachable concrete class fast-path (1..8 classes) + cold fallback
              (when (and cands (<= (length cands) 8))
                (let* ((ftype (fact-type split-fact))
                       (cand-union (if (rest cands) (cons 'or cands) (first cands)))
                       (exhaustive-p
                         (and (not (eq ftype t))
                              (multiple-value-bind (sub certain)
                                  (ignore-errors (subtypep ftype cand-union))
                                (and certain sub))))
                       (arms nil)
                       (branch-facts nil))
                  (dolist (ty cands)
                    (multiple-value-bind (bbody bfact) (specialize-for-type ty)
                      (push (list (record-type-predicate-form configuration ty temp-var) bbody) arms)
                      (push bfact branch-facts)))
                  (setf arms (nreverse arms)
                        branch-facts (nreverse branch-facts))
                  (let* ((joined (reduce (lambda (a b) (fact-union configuration a b)) branch-facts))
                         (fallback-call (unless exhaustive-p
                                          (generic-cold-fallback-form configuration plan temporaries facts)))
                         (cond-form
                           `(let ,(mapcar #'list temporaries arguments)
                              (declare (ignorable ,@temporaries))
                              (cond ,@arms
                                    ,@(unless exhaustive-p `((t ,fallback-call))))))
                         (result-fact
                           (if exhaustive-p
                               joined
                               (let ((obs (remove-duplicates
                                           (loop for bf in branch-facts
                                                 append (or (fact-observed-types bf)
                                                            (when (find (fact-type bf)
                                                                        (unit-plan-layouts (configuration-plan configuration))
                                                                        :key #'class-description-type :test #'eq)
                                                              (list (fact-type bf)))))
                                           :test #'equal)))
                                 (make-fact :type t :observed-types obs)))))
                    (return-from specialize-generic-call (values cond-form result-fact)))))
              ;; 2. Exhaustive small-union inline specialization (<= 8 matching axis cuts)
              (when (<= (length coords) 8)
                (let ((arms nil) (branch-facts nil) (has-default nil))
                  (dolist (coord coords)
                    (let* ((cut (nth coord axis))
                           (kind (dispatch-domain-kind cut))
                           (cut-type (cond ((member kind '(:any :other)) (fact-type split-fact))
                                           ((dispatch-domain-excluded cut)
                                            `(and ,(dispatch-domain-type cut)
                                                  (not (or ,@(dispatch-domain-excluded cut)))))
                                           (t (dispatch-domain-type cut))))
                           (pred (dispatch-cut-predicate-form configuration cut temp-var)))
                      (when (eq pred t) (setf has-default t))
                      ;; Specialize directly into the cut's clause!
                      (let* ((sub-facts (copy-list facts))
                             (narrowed (fact-narrowed-to-type split-fact cut-type)))
                        (setf (nth split-pos sub-facts) narrowed)
                        (multiple-value-bind (bbody bfact)
                            (if (member kind '(:any :other))
                                ;; For :any/:other, select the clause matching this exact coordinate
                                (let* ((other-indices
                                         (let ((acc '(0)))
                                           (loop for ax in axes for ax-i from 0
                                                 for cs = (if (= ax-i split-pos) (list coord) (nth ax-i axis-coords))
                                                 do (setf acc (loop for p in acc append
                                                                (loop for c in cs collect (+ (* p (length ax)) c)))))
                                           acc))
                                       (other-clauses
                                         (remove-duplicates
                                          (mapcar (lambda (idx)
                                                    (find-if (lambda (cl) (member idx (generic-clause-indices cl)))
                                                             (generic-plan-clauses plan)))
                                                  other-indices))))
                                  (if (and (first other-clauses) (= (length other-clauses) 1))
                                      (let ((cl (first other-clauses)))
                                        (if variable-tail
                                            (let ((*direct-forward-args* temporaries)
                                                  (*direct-forward-facts* sub-facts))
                                              (specialize-form configuration
                                                               (canonical-source (cons 'progn (generic-clause-direct-body cl)))
                                                               environment))
                                            (specialize-lambda-call
                                             configuration
                                             (list (append (generic-plan-arguments plan)
                                                           (when (generic-plan-optional-count plan) (list (generic-plan-optional-count plan)))
                                                           (list (generic-plan-overflow plan)))
                                                   (canonical-source (cons 'progn (generic-clause-body cl))))
                                             (append temporaries (make-list (- (+ required (generic-plan-optional plan)) (length temporaries)))
                                                     (when (generic-plan-optional-count plan) (list supplied)) (list nil))
                                             (append sub-facts (loop repeat (- (+ required (generic-plan-optional plan)) (length sub-facts)) collect (literal-fact nil))
                                                     (when (generic-plan-optional-count plan) (list (literal-fact supplied))) (list (literal-fact nil)))
                                             environment)))
                                      (values (generic-cold-fallback-form configuration plan temporaries sub-facts)
                                              (make-fact))))
                                (specialize-generic-call configuration plan temporaries sub-facts environment))
                          (push (list pred bbody) arms)
                          (push bfact branch-facts)))))
                  (setf arms (nreverse arms)
                        branch-facts (nreverse branch-facts))
                  (let ((joined (reduce (lambda (a b) (fact-union configuration a b)) branch-facts))
                        (fallback-call (unless has-default
                                         (generic-cold-fallback-form configuration plan temporaries facts))))
                    (return-from specialize-generic-call
                      (values `(let ,(mapcar #'list temporaries arguments)
                                 (declare (ignorable ,@temporaries))
                                 (cond ,@arms
                                       ,@(unless has-default `((t ,fallback-call)))))
                              (if has-default joined (make-fact)))))))))))
      ;; Wide abstract/dead branch (> 8 cuts, no observed/reachable subclass): emit cold fallback.
      (values (generic-cold-fallback-form configuration plan arguments facts)
              (make-fact)))))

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
         (receiver (nth object-index facts))
         (type (fact-type receiver))
         (cases (slot-plan-cases plan))
         (row (find-if (lambda (row) (subtypep type (slot-case-type row))) cases))
         (unique (and (null row) (= (length cases) 1))))
    (unless (or row unique)
      ;; Multi-row physical slot resolution via observed/reachable classes or small inline union.
      (let* ((matching-rows
               (loop for c in cases
                     unless (multiple-value-bind (disjoint certain)
                                (ignore-errors (subtypep `(and ,type ,(slot-case-type c)) nil))
                              (and certain disjoint))
                       collect c))
             (cands (fact-candidate-concrete-types configuration receiver))
             (cand-rows
               (when cands
                 (remove-duplicates
                  (loop for ty in cands
                        for r = (find-if (lambda (c) (subtypep ty (slot-case-type c))) cases)
                        when r collect r))))
             (chosen (cond ((and cand-rows (<= (length cand-rows) 8)) cand-rows)
                           ((and matching-rows (<= (length matching-rows) 8)) matching-rows)
                           (t nil))))
        (when chosen
          (let* ((exhaustive-p (and (null (set-difference matching-rows chosen))
                                    (not (eq type t))
                                    (subtypep type
                                              (if (null (rest chosen))
                                                  (slot-case-type (first chosen))
                                                  `(or ,@(mapcar #'slot-case-type chosen))))))
                 (temporaries (loop repeat (length arguments) collect (gensym "SARG")))
                 (obj-var (nth object-index temporaries))
                 (arms nil)
                 (branch-facts nil))
            (dolist (c chosen)
              (let ((sub-facts (copy-list facts)))
                (setf (nth object-index sub-facts)
                      (fact-narrowed-to-type receiver (slot-case-type c)))
                (multiple-value-bind (bbody bfact)
                    (specialize-slot-call configuration plan temporaries sub-facts environment)
                  (push (list `(,(slot-case-predicate c) ,obj-var) bbody) arms)
                  (push bfact branch-facts))))
            (setf arms (nreverse arms)
                  branch-facts (nreverse branch-facts))
            (let* ((joined (reduce (lambda (a b) (fact-union configuration a b)) branch-facts))
                   (sname (slot-plan-name plan))
                   (fallback (if (consp sname) `(funcall #',sname ,@temporaries) `(,sname ,@temporaries)))
                   (result-fact
                     (if exhaustive-p
                         joined
                         (let ((obs (remove-duplicates
                                     (loop for bf in branch-facts
                                           append (or (fact-observed-types bf)
                                                      (when (find (fact-type bf)
                                                                  (unit-plan-layouts (configuration-plan configuration))
                                                                  :key #'class-description-type :test #'eq)
                                                        (list (fact-type bf)))))
                                     :test #'equal)))
                           (make-fact :type (if (eq (slot-plan-operation plan) :write) (fact-type (first facts)) t)
                                      :observed-types obs)))))
              (return-from specialize-slot-call
                (values `(let ,(mapcar #'list temporaries arguments)
                           (declare (ignorable ,@temporaries))
                           (cond ,@arms
                                 ,@(unless exhaustive-p `((t ,fallback)))))
                        result-fact))))))
      ;; Wide abstract/dead branch (> 8 rows, no observed/reachable subclass): emit cold fallback.
      (dolist (f facts) (audit-callable-transfer configuration f (slot-plan-slot plan)))
      (let ((sname (slot-plan-name plan)))
        (return-from specialize-slot-call
          (values (if (consp sname) `(funcall #',sname ,@arguments) `(,sname ,@arguments))
                  (make-fact :type (if (eq (slot-plan-operation plan) :write) (fact-type (first facts)) t))))))
    (setf row (or row (first cases)))
    ;; Raw operations still depend on future publications of this field.
    ;; This includes mutations inside any materialized effective-method body.
    (when (eq (slot-plan-operation plan) :write)
      (audit-callable-transfer configuration (first facts) 'slot-write))
    (when (member (slot-plan-operation plan) '(:write :unbind))
      (record-configuration-mutation configuration (slot-case-field row) (nth object-index facts)))
    (let* ((bound-acc (slot-case-bound-accessor row))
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
               (obs-types (gethash (slot-case-field row) (configuration-inferred-mutable-types configuration)))
               (obs-vec-types (gethash (slot-case-field row) (configuration-inferred-vector-slot-types configuration)))
               (result (case (slot-plan-operation plan)
                         (:read (cond ((null roles)
                                       (let ((type (cond ((not (eq (slot-case-value-type row) t))
                                                          (slot-case-value-type row))
                                                         ((and bound-proven-p
                                                               (not (eq (slot-case-declared-type row) t)))
                                                          (slot-case-declared-type row))
                                                         (t t))))
                                         (make-fact :type type
                                                    :observed-types obs-types
                                                    :observed-vector-types obs-vec-types)))
                                      ((eq role-mode :inferred-vector)
                                       (let ((types (remove-duplicates
                                                     (mapcar #'generalized-role-type values)
                                                     :test #'equal)))
                                         (make-fact :type (if (null (rest types)) (first types) (cons 'or types))
                                                    :vector-role-values (remove nil values)
                                                    :observed-vector-types obs-vec-types)))
                                      ;; A singleton role is an identity guarantee,
                                      ;; unlike an ordinary mutable field's value.
                                      ((null (rest values)) (literal-fact (first values)))
                                      (t (let ((types (remove-duplicates
                                                       (mapcar #'generalized-role-type values)
                                                       :test #'equal)))
                                           (make-fact :type (if (null (rest types)) (first types) (cons 'or types))
                                                      :role-values values
                                                      :observed-vector-types obs-vec-types)))))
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
    (when (and (member name '(svref aref)) (= (length facts) 2))
      (let ((obs-vtypes
              (or (fact-observed-vector-types (first facts))
                  (and (fact-known (first facts))
                       (simple-vector-p (fact-value (first facts)))
                       (gethash (fact-value (first facts))
                                (configuration-inferred-vector-types configuration))))))
        (when obs-vtypes
          (return-from specialize-native-call
            (values (cons name arguments)
                    (make-fact :type t :observed-types obs-vtypes))))))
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

(defun specialize-construction-call (configuration name arguments facts)
  (dolist (f facts)
    (audit-callable-transfer configuration f name))
  (let* ((plan (configuration-plan configuration))
         (layouts (unit-plan-layouts plan))
         (alloc-layout (find name layouts :key #'class-description-allocator :test #'eq))
         (ctor-layout (unless alloc-layout
                        (find name layouts :key #'class-description-constructor :test #'eq))))
    (cond
      (alloc-layout
       (values (cons name arguments)
               (make-fact :type (class-description-type alloc-layout))))
      (ctor-layout
       (values (cons name arguments)
               (make-fact :type (class-description-type ctor-layout))))
      ;; Closed MAKE-INSTANCE: dispatch directly to the class constructor when class name is known,
      ;; preserving any side effects in the class-designator expression!
      ((and (consp facts) (fact-known (first facts)) (symbolp (fact-value (first facts))))
       (let ((target (find (fact-value (first facts)) layouts :key #'class-description-name :test #'eq)))
         (if target
             (multiple-value-bind (body fact)
                 (specialize-construction-call configuration (class-description-constructor target)
                                               (rest arguments) (rest facts))
               (let ((class-arg (first arguments)))
                 (values (if (or (atom class-arg) (eq (first class-arg) 'quote))
                             body
                             `(progn ,class-arg ,body))
                         fact)))
             (values (cons name arguments) (make-fact)))))
      (t
       (values (cons name arguments) (make-fact))))))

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
           (specialize-construction-call configuration name arguments facts))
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
