(in-package #:snowgrave)

;;; Partition dispatch domains and share one effective body per ordered method list.

(defun native-cuts-disjoint-p (left right)
  (multiple-value-bind (answer certainp)
      (subtypep `(and ,(cl:class-name left) ,(cl:class-name right)) nil)
    (and certainp answer)))

(defun native-class-subtype-p (left right)
  (member right (closer-mop:class-precedence-list left)))

(defun generic-axis-cuts (build methods position)
  (let* ((specializers (remove-duplicates
                       (mapcar (lambda (method) (nth position (closer-mop:method-specializers method))) methods)))
         (owned-specializers
           (remove-if-not (lambda (class)
                            (or (source-class-for-metaobject build class)
                                (source-struct-for-metaobject build class)))
                          specializers))
         (native (remove-if (lambda (class)
                              (or (eq class (find-class t))
                                  (source-class-for-metaobject build class)
                                  (source-struct-for-metaobject build class)))
                            specializers)))
    (when (every (lambda (class) (eq class (find-class t))) specializers)
      (return-from generic-axis-cuts (list (make-dispatch-cut :kind :any :type t :class (find-class t)))))
    ;; Nested or disjoint native cuts have an exact nominal representative.
    ;; An unresolved intersection would need another cell, never a sample.
    (loop for tail on native do
      (dolist (other (rest tail))
        (unless (or (native-class-subtype-p (first tail) other)
                    (native-class-subtype-p other (first tail))
                    (native-cuts-disjoint-p (first tail) other))
          (unsupported :native-partition "Overlapping native classes ~S and ~S need an explicit partition."
                       (cl:class-name (first tail)) (cl:class-name other)))))
    (setf native (stable-sort native #'> :key (lambda (class) (length (closer-mop:class-precedence-list class)))))
    (let* ((relevant-records
             (when owned-specializers
               (loop for name in (build-classes build)
                     for class = (source-specializer-class build name)
                     for cpl = (closer-mop:class-precedence-list class)
                     when (some (lambda (spec) (member spec cpl)) owned-specializers)
                       collect (make-dispatch-cut :kind :record :type name :class class))))
           (relevant-structs
             (when owned-specializers
               (stable-sort
                (loop for name in (build-structs build)
                      for class = (and (source-struct-class-p build name)
                                       (source-specializer-class build name))
                      for cpl = (and class (closer-mop:class-precedence-list class))
                      when (and cpl (some (lambda (spec) (member spec cpl)) owned-specializers))
                        collect (make-dispatch-cut :kind :struct :type name :class class))
                #'>
                :key (lambda (cut) (length (closer-mop:class-precedence-list (dispatch-cut-class cut))))))))
      (append relevant-records
              relevant-structs
              (loop for tail on native for index from 0
                    collect (make-dispatch-cut :kind :native :type (cl:class-name (first tail)) :class (first tail)
                                       :excluded (mapcar #'cl:class-name (subseq native 0 index))))
              (list (make-dispatch-cut :kind :other :type t :class (find-class t)
                                       :excluded (append (mapcar #'dispatch-cut-type relevant-records)
                                                         (mapcar #'dispatch-cut-type relevant-structs)
                                                         (mapcar #'cl:class-name native))))))))

(defun axis-cut-test (build cut value)
  (case (dispatch-cut-kind cut)
    (:any t)
    (:record (closed-exact-class-test build (dispatch-cut-type cut) value))
    (:struct
     `(and (typep ,value 'structure-object)
           (eq (type-of ,value) ',(closed-name build (dispatch-cut-type cut)))))
    ;; Every admitted native specializer is a CL built-in-class other than T,
    ;; strictly disjoint from every closed DEFSTRUCT record class.
    (:native
     (let ((excluded (dispatch-cut-excluded cut)))
       (if excluded
           `(and (typep ,value ',(dispatch-cut-type cut))
                 (not (or ,@(mapcar (lambda (name) `(typep ,value ',name)) excluded))))
           `(typep ,value ',(dispatch-cut-type cut)))))
    (otherwise
     (let ((excluded (dispatch-cut-excluded cut)))
       (if excluded
           `(not (or ,@(mapcar (lambda (name)
                                 (cond ((source-class-p build name)
                                        (closed-exact-class-test build name value))
                                       ((source-struct-class-p build name)
                                        `(and (typep ,value 'structure-object)
                                              (eq (type-of ,value) ',(closed-name build name))))
                                       (t `(typep ,value ',name))))
                               excluded)))
           t)))))

(defun method-cartesian-product (axes)
  (if (null axes) (list nil)
      (loop for item in (first axes) append
        (loop for tail in (method-cartesian-product (rest axes)) collect (cons item tail)))))

(defun emit-miss-path (build)
  ;; One shared miss implementation instead of a copy per dispatcher.
  (let ((generic (gensym "GENERIC")) (arguments (gensym "ARGUMENTS"))
        (dispatcher (gensym "DISPATCHER")))
    (emit-form
     build
     `(defun ,(closed-name build '%record-no-applicable) (,generic ,arguments ,dispatcher)
        (restart-case
            (error 'simple-error :format-control "No applicable method for ~S with arguments ~S."
                   :format-arguments (list ,generic ,arguments))
          (retry () :report "Retry the closed generic function."
            (apply ,dispatcher ,arguments)))))))

(defun no-applicable-method-form (build generic arguments)
  `(,(closed-name build '%record-no-applicable) ',generic ,arguments
    #',(closed-name build generic)))

(defun no-next-method-form (generic arguments)
  `(error 'simple-error :format-control "No next method for ~S with arguments ~S."
          :format-arguments (list ',generic ,arguments)))

(defun no-primary-method-form (generic arguments)
  `(error 'simple-error :format-control "No primary method for ~S with arguments ~S."
          :format-arguments (list ',generic ,arguments)))

(defun generic-validator-form (build gf applicable arguments)
  (let* ((shape (method-lambda-shape (closer-mop:generic-function-lambda-list gf)))
         (method-shapes (mapcar (lambda (method) (method-lambda-shape (closer-mop:method-lambda-list method))) applicable))
         (keys (remove-duplicates (append (lambda-shape-keys shape)
                                          (loop for item in method-shapes append (lambda-shape-keys item)))))
         (allow (or (lambda-shape-allow shape) (some #'lambda-shape-allow method-shapes)))
         (required (loop repeat (length (lambda-shape-required shape)) collect (gensym "REQUIRED")))
         (optional (loop repeat (length (lambda-shape-optional shape)) collect (gensym "OPTIONAL")))
         (rest (when (lambda-shape-rest shape) (gensym "REST")))
         (key-variables (mapcar (lambda (key) (list (list key (gensym "KEY")))) keys))
         (variables (append required optional (when rest (list rest))
                            (when (lambda-shape-keyp shape) (mapcar #'cadar key-variables))))
         (name (fresh-name build "ARGUMENTS")))
    (emit-form build
               `(defun ,name (,@required
                             ,@(when optional (cons '&optional optional))
                             ,@(when rest (list '&rest rest))
                             ,@(when (lambda-shape-keyp shape) (cons '&key key-variables))
                             ,@(when (and (lambda-shape-keyp shape) allow) '(&allow-other-keys)))
                  ,@(when variables `((declare (ignore ,@variables))))
                  (values)))
    (values `(apply #',name ,arguments) name)))

(defun axis-strides (axes)
  "Row-major stride per axis in the flattened cell index."
  (loop for tail on axes
        collect (apply #'* (mapcar #'length (rest tail)))))

(defun method-axis-index-form (build axis argument)
  ;; Exact owned classes, owned structs, and admitted native cuts partition one
  ;; argument. Dispatch owned records/structs via O(1) CASE over TYPE-OF to
  ;; avoid O(N^3) negated-type intersections in large multi-system units.
  (let ((struct-or-record-cuts
          (loop for cut in axis for index from 0
                when (member (dispatch-cut-kind cut) '(:record :struct))
                  collect (cons cut index))))
    (cond
      ((null (rest axis)) 0)
      ((and (<= (length struct-or-record-cuts) 4)
            (notany (lambda (pair) (eq (dispatch-cut-kind (car pair)) :struct))
                    struct-or-record-cuts))
       `(cond ,@(loop for tail on axis for index from 0
                      collect `(,(if (rest tail) (axis-cut-test build (first tail) argument) t)
                                 ,index))))
      (t
       (let ((non-record-cuts (loop for cut in axis for index from 0
                                    unless (member (dispatch-cut-kind cut) '(:record :struct))
                                      collect (cons cut index)))
             (hit (gensym "RECORD-INDEX")))
         `(let ((,hit (when (typep ,argument 'structure-object)
                        (case (type-of ,argument)
                          ,@(loop for (cut . index) in struct-or-record-cuts
                                  for closed-type = (if (eq (dispatch-cut-kind cut) :record)
                                                        (class-description-type
                                                         (find-record-class build (dispatch-cut-type cut)))
                                                        (closed-name build (dispatch-cut-type cut)))
                                  collect `(,closed-type ,index))))))
            (if ,hit ,hit
                (cond
                  ,@(loop for tail on non-record-cuts
                          for (cut . index) = (first tail)
                          collect `(,(if (rest tail)
                                         `(typep ,argument ',(dispatch-cut-type cut))
                                         t)
                                    ,index))))))))))

(defun generic-method-groups (build generic gf axes)
  "Group cell indices by the MOP's ordered applicable-method list."
  (declare (ignore build))
  (let ((groups nil))
    (loop for cell in (method-cartesian-product axes)
          for index from 0
          do (multiple-value-bind (applicable certainp)
                 (closer-mop:compute-applicable-methods-using-classes gf (mapcar #'dispatch-cut-class cell))
               (unless certainp
                 (unsupported :method-applicability
                              "The MOP cannot establish class-only applicability for ~S." generic))
               (when applicable
                 (let ((group (assoc applicable groups :test #'equal)))
                   (if group (push index (cdr group))
                       (push (list applicable index) groups))))))
    (nreverse groups)))

(defun generic-dispatch-clauses (build generic gf shape axes abi overflow)
  ;; Share each effective body across all cells with the same method list.
  ;; Repeating those bodies makes the host compiler's control-flow graph grow
  ;; unnecessarily, especially when most cells have no applicable method.
  (let ((clauses nil)
        (no-primary-indices nil)
        (direct-key-p (and (method-call-abi-list-parameter abi)
                           (lambda-shape-keyp shape)
                           (not (lambda-shape-rest shape)))))
    (dolist (group (generic-method-groups build generic gf axes))
      (destructuring-bind (applicable . indices) group
        (multiple-value-bind (effective options no-primary-p)
            (effective-method-source build generic gf applicable)
          (when options
            (unsupported :effective-options
                         "~S returned unsupported effective-method options." generic))
          (if no-primary-p
              (setf no-primary-indices (nconc no-primary-indices (nreverse indices)))
              (multiple-value-bind (validator-form validator-name)
                  (if (method-call-abi-list-parameter abi)
                      (generic-validator-form build gf applicable (method-call-abi-list-parameter abi))
                      (values `(when ,overflow
                                 (error ',(closed-name build '%program-error)
                                        :format-control "Too many arguments for closed generic ~S."
                                        :format-arguments (list ',generic)))
                              nil))
                (let ((direct-eff (when direct-key-p
                                    (emit-direct-effective-source build generic effective))))
                  (push (make-generic-clause
                         :indices (nreverse indices)
                         :body (list validator-form
                                     (emit-effective-source build generic effective abi))
                         :direct-body (when (and direct-eff validator-name)
                                        (list (list (closed-name build '%direct-call)
                                                    (list 'quote validator-name))
                                              direct-eff)))
                        clauses)))))))
    (when no-primary-indices
      (push (make-generic-clause
             :indices no-primary-indices
             :body (list (no-primary-method-form
                          generic (or (method-call-abi-list-parameter abi)
                                      `(append ,(call-abi-list abi) ,overflow)))))
            clauses))
    (nreverse clauses)))

(defun project-dispatch-domains (build axes)
  ;; Projection is explicit: class metaobjects stay in builder-only cuts.
  (mapcar (lambda (axis)
            (mapcar (lambda (cut)
                      (case (dispatch-cut-kind cut)
                        (:record
                         (make-dispatch-domain
                          :kind :record
                          :type (class-description-type (find-record-class build (dispatch-cut-type cut)))))
                        (:struct
                         (make-dispatch-domain
                          :kind :struct
                          :type (closed-name build (dispatch-cut-type cut))
                          :excluded (mapcar (lambda (d) (closed-name build d))
                                            (struct-descendants build (dispatch-cut-type cut)))))
                        (:native
                         (make-dispatch-domain
                          :kind :native
                          :type (dispatch-cut-type cut)
                          :excluded (copy-list (dispatch-cut-excluded cut))))
                        (otherwise
                         (make-dispatch-domain
                          :kind (dispatch-cut-kind cut)
                          :type (dispatch-cut-type cut)))))
                    axis))
          axes))

(defun generic-entry-lambda-list (abi supplied overflow)
  (if (method-call-abi-list-parameter abi)
      `(&rest ,(method-call-abi-list-parameter abi))
      (let ((required (method-call-abi-required abi))
            (arguments (method-call-abi-arguments abi)))
        (append (subseq arguments 0 required)
                (when supplied
                  `(&optional ,@(loop for variable in (nthcdr required arguments)
                                      for present in supplied collect `(,variable nil ,present))))
                ;; Preserve applicability-before-excess-arity. Valid bounded
                ;; calls have an empty tail.
                `(&rest ,overflow)))))

(defun generic-cell-index-form (build axes abi)
  "Flattened cell index, computed directly instead of by repeated SETF."
  (let ((forms (loop for axis in axes for position from 0
                     collect (method-axis-index-form
                              build axis (call-abi-argument abi position)))))
    (cond ((null forms) 0)
          ((null (cdr forms)) (car forms))
          (t (cons '+ (loop for form in forms
                            for stride in (axis-strides axes)
                            collect (if (= stride 1) form (list '* stride form))))))))

(defun generic-entry-form (build generic shape axes abi overflow clauses)
  (let* ((arguments (method-call-abi-list-parameter abi))
        (required (length (lambda-shape-required shape)))
        (supplied (loop repeat (length (lambda-shape-optional shape)) collect (gensym "SUPPLIED")))
        (count (method-call-abi-optional-count abi))
        (entry-checks
          (when (member generic (getf (build-declaration build) :entries) :test #'equal)
            (let ((domains (second (assoc generic (getf (build-declaration build) :external-domains) :test #'equal))))
              (unless (= required (length domains))
                (unsupported :entry-domain
                             "Entry ~S needs one declared domain per required parameter." generic))
              (loop for pos below required
                    for domain in domains
                    for var = (call-abi-argument abi pos)
                    collect `(unless ,(entry-domain-test build domain var)
                               (error 'type-error :datum ,var :expected-type ',domain))))))
        (cell-index (gensym "CELL")))
    `(defun ,(closed-name build generic) ,(generic-entry-lambda-list abi supplied overflow)
       ,@(when (and arguments (plusp required))
           (list `(when (< (length ,arguments) ,required)
                    (error ',(closed-name build '%program-error)
                           :format-control "Too few arguments for closed generic ~S: ~S."
                           :format-arguments (list ',generic ,arguments)))))
       ,@entry-checks
       (let (,@(when count
                 (list `(,count (cond ,@(loop for present in (reverse supplied)
                                              for seen downfrom (length supplied)
                                              collect `(,present ,seen))
                                      (t 0))))))
        (let ((,cell-index ,(generic-cell-index-form build axes abi)))
          ,(let* ((total-cells (reduce #'* axes :key #'length :initial-value 1))
                  (large-clause-p (some (lambda (c) (> (length (generic-clause-indices c)) 16)) clauses)))
             (if (and large-clause-p (plusp total-cells))
                 (let* ((miss-tag (length clauses))
                        (table (make-array total-cells :initial-element miss-tag)))
                   (loop for clause in clauses for tag from 0 do
                     (dolist (idx (generic-clause-indices clause))
                       (setf (svref table idx) tag)))
                   `(case (svref ',table ,cell-index)
                      ,@(loop for clause in clauses for tag from 0
                              collect (cons tag (generic-clause-body clause)))
                      (otherwise
                       ,(no-applicable-method-form
                         build generic (if arguments arguments `(append ,(call-abi-list abi) ,overflow))))))
                 `(case ,cell-index
                    ,@(mapcar (lambda (clause)
                                (cons (generic-clause-indices clause) (generic-clause-body clause)))
                              clauses)
                    (otherwise
                     ,(no-applicable-method-form
                       build generic (if arguments arguments `(append ,(call-abi-list abi) ,overflow))))))))))))

(defun emit-one-generic (build generic)
  (let* ((gf (validate-generic-methods build generic (generic-open-function build generic)))
         (methods (closer-mop:generic-function-methods gf))
         (shape (method-lambda-shape (closer-mop:generic-function-lambda-list gf)))
         (required (length (lambda-shape-required shape)))
         (axes (loop for position below required collect (generic-axis-cuts build methods position)))
         (abi (make-generic-call-abi shape))
         (overflow (unless (method-call-abi-list-parameter abi) (gensym "EXCESS-ARGUMENTS")))
         (*method-source-cache* (make-hash-table :test #'equal))
         (clauses (generic-dispatch-clauses build generic gf shape axes abi overflow)))
    (push (make-generic-plan :name (closed-name build generic) :source generic
                :required required :optional (length (lambda-shape-optional shape))
                :variable-tail (not (null (method-call-abi-list-parameter abi)))
                :arguments (method-call-abi-arguments abi)
                :optional-count (method-call-abi-optional-count abi)
                :overflow overflow :axes (project-dispatch-domains build axes) :clauses clauses)
          (build-generic-plans build))
    (emit-form build (generic-entry-form build generic shape axes abi overflow clauses))))

(defun emit-generics (build)
  (when (build-generics build) (emit-miss-path build))
  (dolist (generic (build-generics build)) (emit-one-generic build generic)))
