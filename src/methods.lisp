(in-package #:snowgrave)

;;; Validate the MOP boundary and materialize ordinary method functions.

(defparameter *stock-miss-methods*
  (loop for name in '(no-applicable-method no-next-method)
        collect (list name
                      (loop for method in (closer-mop:generic-function-methods (fdefinition name))
                            when (and (null (method-qualifiers method))
                                      (every (lambda (class)
                                               (member (class-name class)
                                                       '(t generic-function standard-generic-function method standard-method)))
                                             (closer-mop:method-specializers method)))
                              collect (list method (closer-mop:method-function method))))))

(defvar *method-source-cache* nil)

(defun generic-open-function (build name)
  (fdefinition (if (member name '(initialize-instance shared-initialize))
                   name (open-name build name))))

(defun method-lambda-shape (lambda-list)
  (let ((mode :required) (required nil) (optional nil) (rest nil)
        (keys nil) (keyp nil) (allow nil))
    (dolist (item lambda-list)
      (cond ((eq item '&optional) (setf mode :optional))
            ((eq item '&rest) (setf mode :rest))
            ((eq item '&key) (setf mode :key keyp t))
            ((eq item '&allow-other-keys) (setf allow t))
            ((eq item '&aux) (setf mode :aux))
            ((eq mode :required) (push item required))
            ((eq mode :optional) (push item optional))
            ((eq mode :rest) (setf rest item mode :after-rest))
            ((eq mode :key)
             (let ((binding (if (consp item) (first item) item)))
               (push (if (consp binding) (first binding)
                         (intern (symbol-name binding) :keyword)) keys)))))
    (make-lambda-shape :required (nreverse required) :optional (nreverse optional)
          :rest rest :keyp keyp :keys (nreverse keys) :allow allow)))

(defun permissive-method-lambda-list (lambda-list)
  ;; The generic validates the union of accepted keys. Each participating
  ;; ordinary method must then accept keys belonging to another method.
  (if (and (member '&key lambda-list) (not (member '&allow-other-keys lambda-list)))
      (let ((aux (position '&aux lambda-list)))
        (append (if aux (subseq lambda-list 0 aux) lambda-list)
                '(&allow-other-keys) (when aux (nthcdr aux lambda-list))))
      lambda-list))

(defun source-struct-for-metaobject (build class)
  (find-if (lambda (name)
             (and (source-struct-class-p build name)
                  (eq class (find-class (open-name build name) nil))))
           (build-structs build)))

(defun source-specializer-class (build name)
  (find-class (if (or (source-class-p build name)
                      (source-struct-class-p build name))
                  (open-name build name) name)))

(defun owned-method-source (build generic method)
  (find-if
   (lambda (form)
     (and (equal (second form) generic)
          (multiple-value-bind (qualifiers lambda-list body) (method-parts form)
            (declare (ignore body))
            (and (equal qualifiers (cl:method-qualifiers method))
                 (equal (loop for parameter in lambda-list
                              until (member parameter lambda-list-keywords)
                              for specializer = (if (consp parameter) (second parameter) t)
                              collect (and (symbolp specializer)
                                           (source-specializer-class build specializer)))
                        (closer-mop:method-specializers method))))))
   (build-method-sources build)))

(defun validate-method-next-syntax (form)
  ;; This small profile admits only the original-argument continuation.
  ;; Conservatively reserve its spelling even in a nested local binding.
  (labels ((visit (node)
             (when (consp node)
               (cond ((eq (first node) 'quote) nil)
                     ((and (eq (first node) 'call-next-method) (rest node))
                      (unsupported :changed-next-method
                                   "Only direct zero-argument CALL-NEXT-METHOD is admitted."))
                     ((and (eq (first node) 'function) (eq (second node) 'call-next-method))
                      (unsupported :next-method-capture
                                   "Capturing CALL-NEXT-METHOD can bypass the original-argument continuation."))
                     (t (mapc #'visit node))))))
    (visit form)))

(defun validate-stock-miss-protocol (generic method)
  (dolist (baseline *stock-miss-methods*)
    (when (or method (eq (first baseline) 'no-applicable-method))
    (let* ((name (first baseline))
           (arguments (if (eq name 'no-applicable-method) (list generic)
                          (list generic method)))
           (applicable (cl:compute-applicable-methods (fdefinition name) arguments)))
      (unless (and (= (length applicable) 1)
                   (let ((saved (assoc (first applicable) (second baseline))))
                     (and saved (eq (closer-mop:method-function (first applicable)) (second saved)))))
        (unsupported :miss-protocol "~S has a replaced or extended miss protocol." name))))))

(defun validate-generic-methods (build generic gf)
  (unless (member (class-of gf) (list (find-class 'standard-generic-function)
                                    (find-class 'closer-mop:standard-generic-function)))
    (unsupported :generic-metaclass "~S is not a standard generic function." generic))
  ;; Validate owned declarations rather than host-specific combination identity.
  (source-method-combination build generic)
  (validate-stock-miss-protocol gf nil)
  (dolist (method (closer-mop:generic-function-methods gf))
    (unless (let ((combination (source-method-combination build generic)))
              (member (cl:method-qualifiers method)
                      (if (eq (first combination) 'standard) '(nil (:before) (:after) (:around))
                          (list (list (second combination)) '(:around))) :test #'equal))
      (unsupported :method-qualifiers "Unsupported qualifiers in ~S." generic))
    (dolist (specializer (closer-mop:method-specializers method))
      (when (typep specializer 'closer-mop:eql-specializer)
        (unsupported :eql-specializer "EQL-specialized ~S needs an identity partition." generic))
      (unless (or (eq specializer (find-class t))
                  (source-class-for-metaobject build specializer)
                  (source-struct-for-metaobject build specializer)
                  (and (or (typep specializer 'built-in-class)
                           #+sbcl (typep specializer 'sb-pcl::system-class))
                       (member (cl:class-name specializer)
                               (getf (build-declaration build) :universe))))
        (unsupported :specializer "~S has an undeclared or unsupported native specializer ~S."
                     generic (cl:class-name specializer))))
    (validate-stock-miss-protocol gf method))
  gf)

(defun method-continuation-uses (lambda-list declarations executable)
  "Which continuation functions the method body and its initforms can reach."
  (let ((uses nil))
    (labels ((visit (node)
               (when (consp node)
                 (unless (eq (first node) 'quote)
                   (case (first node)
                     (call-next-method (pushnew :next uses))
                     (next-method-p (pushnew :nextp uses)))
                   (mapc #'visit node)))))
      (mapc #'visit (list* lambda-list declarations executable)))
    uses))

(defun method-argument-types (build method)
  (loop for specializer in (closer-mop:method-specializers method)
        for source = (or (source-class-for-metaobject build specializer)
                         (source-struct-for-metaobject build specializer)
                         (cl:class-name specializer))
        collect (rewrite-type build source :closed)))

(defun method-argument-declarations (abi types)
  ;; Only fresh ABI parameters carry the entry specializers. A method's own
  ;; parameter bindings remain separate and can still be assigned by its body.
  (let ((specs (loop for argument in (method-call-abi-arguments abi)
                     for type in types unless (eq type t)
                     collect `(type ,type ,argument))))
    (when specs (list (cons 'declare specs)))))

(defun emitted-method-function (build generic method next-methods abi)
  (let* ((key (list method next-methods))
         (existing (gethash key *method-source-cache*)))
    (when existing (return-from emitted-method-function existing))
    (let* ((name (fresh-name build "METHOD"))
           (next-name (gensym "CALL-NEXT-METHOD"))
           (nextp-name (gensym "NEXT-METHOD-P"))
           (next (when next-methods
                   (emit-effective-source build generic
                                          `(call-method ,(first next-methods) ,(rest next-methods))
                                          abi)))
           (source (owned-method-source build generic method))
           (types (method-argument-types build method))
           (declarations (method-argument-declarations abi types)))
      (setf (gethash key *method-source-cache*) name)
      (when (member generic (build-inline-generics build) :test #'equal)
        (pushnew name (build-inline-functions build) :test #'equal))
      (cond
        ((typep method 'closer-mop:standard-accessor-method)
         ;; Stock accessors are terminal field operations, not shared authored
         ;; call graphs. Retain their provenance for configured expansion.
         (push name (build-accessor-functions build))
         (let* ((slot (closer-mop:slot-definition-name (closer-mop:accessor-method-slot-definition method)))
                (readerp (typep method 'closer-mop:standard-reader-method)))
           (emit-form build
                      `(defun ,name ,(call-abi-parameters abi)
                         ,@declarations
                         ,(if readerp (record-reader-form build (call-abi-argument abi 0) slot)
                              (record-writer-form build (call-abi-argument abi 1) slot
                                                  (call-abi-argument abi 0)))))))
        (source
         (validate-method-next-syntax (cddr source))
         (multiple-value-bind (qualifiers lambda-list body) (method-parts source)
           (declare (ignore qualifiers))
           (multiple-value-bind (declarations executable) (body-parts body)
             (setf declarations (remove-if #'stringp declarations))
             (let* ((ordinary (permissive-method-lambda-list (ordinary-method-lambda-list lambda-list)))
                    (uses (method-continuation-uses lambda-list declarations executable))
                    (method-wrapper
                     `(lambda ,(call-abi-parameters abi)
                        ,@(method-argument-declarations abi types)
                        (flet (,@(when (member :next uses)
                                   (list `(,next-name ()
                                            ,(or next (no-next-method-form generic (call-abi-list abi))))))
                               ,@(when (member :nextp uses)
                                   (list `(,nextp-name () ,(not (null next-methods))))))
                          ;; The continuation scope also surrounds optional
                          ;; and keyword initforms, as it does in DEFMETHOD.
                          ,(call-abi-lambda
                            abi (walk-source-form
                                 `(lambda ,ordinary ,@declarations
                                    ,(source-block-form generic executable))
                                 nil
                                 (lambda (node context environment)
                                   (declare (ignore environment))
                                   (if (and (eq context :eval) (consp node)
                                            (member (first node) '(call-next-method next-method-p)))
                                       (cons (if (eq (first node) 'call-next-method) next-name nextp-name) (rest node))
                                       node))) types)))))
               (emit-form build `(defun ,name ,@(rest (rewrite-form build method-wrapper :closed))))))))
        (t (unsupported :method-source "No owned body for a method of ~S." generic)))
      name)))

(defun emitted-direct-method-function (build generic method next-methods)
  "Emit a direct-argument (non-&rest) method source into BUILD-DIRECT-METHODS for
zero-consing configured specialization of &KEY generics."
  (let* ((key (list :direct method next-methods))
         (existing (gethash key *method-source-cache*)))
    (when existing (return-from emitted-direct-method-function existing))
    (let ((source (owned-method-source build generic method)))
      (unless source (return-from emitted-direct-method-function nil))
      (validate-method-next-syntax (cddr source))
      (let* ((name (fresh-name build "DIRECT-METHOD"))
             (next-expr (when next-methods
                          (emit-direct-effective-source
                           build generic `(call-method ,(first next-methods) ,(rest next-methods)))))
             (next-fn (when (and next-methods (typep (first next-methods) 'closer-mop:method))
                        (emitted-direct-method-function build generic (first next-methods) (rest next-methods)))))
        (when (and next-methods (null next-expr))
          (return-from emitted-direct-method-function nil))
        (setf (gethash key *method-source-cache*) name)
      (when (member generic (build-inline-generics build) :test #'equal)
        (pushnew name (build-inline-functions build) :test #'equal))
        (multiple-value-bind (qualifiers lambda-list body) (method-parts source)
          (declare (ignore qualifiers))
          (multiple-value-bind (declarations executable) (body-parts body)
            (setf declarations (remove-if #'stringp declarations))
            (let* ((ordinary (permissive-method-lambda-list (ordinary-method-lambda-list lambda-list)))
                   (walked
                     (walk-source-form
                      `(lambda ,ordinary ,@declarations
                         ,(source-block-form generic executable))
                      nil
                      (lambda (node context environment)
                        (declare (ignore environment))
                        (if (and (eq context :eval) (consp node))
                            (cond
                              ((eq (first node) 'next-method-p)
                               (not (null next-methods)))
                              ((eq (first node) 'call-next-method)
                               (cond
                                 ((null next-methods)
                                  (no-next-method-form generic (if (rest node) (cons 'list (rest node)) nil)))
                                 ((null (rest node))
                                  next-expr)
                                 (next-fn
                                  (cons next-fn (rest node)))
                                 (t (return-from emitted-direct-method-function nil))))
                              (t node))
                            node))))
                   (rewritten (rewrite-form build walked :closed)))
              (push `(defun ,name ,@(rest rewritten)) (build-direct-methods build))
              (when (member generic (build-inline-generics build) :test #'equal)
                (pushnew name (build-inline-functions build) :test #'equal))
              name)))))))

(defun emit-direct-effective-source (build generic effective)
  "Build a direct-call effective-method form for &KEY configured specialization, or NIL if unsupported."
  (let ((direct-op (closed-name build '%direct-call)))
    (labels ((walk (form)
               (cond ((atom form)
                      (when (typep form 'closer-mop:metaobject)
                        (return-from emit-direct-effective-source nil))
                      form)
                     ((eq (first form) 'quote)
                      (when (typep (second form) 'closer-mop:metaobject)
                        (return-from emit-direct-effective-source nil))
                      form)
                     ((eq (first form) 'macrolet)
                      (cons 'locally (mapcar #'walk (cddr form))))
                     ((eq (first form) 'call-method)
                      (let ((method (second form)) (next (third form)))
                        (if (and (consp method) (eq (first method) 'make-method))
                            (walk (second method))
                            (let ((fn (emitted-direct-method-function build generic method next)))
                              (unless fn (return-from emit-direct-effective-source nil))
                              (list direct-op (list 'quote fn))))))
                     (t (mapcar #'walk form)))))
      (rewrite-form build (walk (normalize-effective-source effective)) :closed))))

(defun emit-effective-source (build generic effective abi)
  "Replace MOP method leaves with ordinary calls; return emitted source."
  (labels ((walk (form)
             (cond ((atom form)
                    (when (typep form 'closer-mop:metaobject)
                      (unsupported :effective-metaobject "A method combination embeds a builder object."))
                    form)
                   ((eq (first form) 'quote)
                    (when (typep (second form) 'closer-mop:metaobject)
                      (unsupported :effective-metaobject "A method combination quotes a builder object."))
                    form)
                   ((eq (first form) 'macrolet)
                    ;; NORMALIZE-EFFECTIVE-SOURCE expanded these lexical macros
                    ;; while method leaves still had their authored syntax.
                    (cons 'locally (mapcar #'walk (cddr form))))
                   ((eq (first form) 'call-method)
                    (let ((method (second form)) (next (third form)))
                      (if (and (consp method) (eq (first method) 'make-method))
                          (walk (second method))
                          `(,(emitted-method-function build generic method next abi)
                            ,@(call-abi-parameters abi)))))
                   (t (mapcar #'walk form)))))
    ;; Composition code and method bodies use the same closed binding rules.
    ;; Generated leaf calls already name ordinary output functions.
    (rewrite-form build (walk (normalize-effective-source effective)) :closed)))
