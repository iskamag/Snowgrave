(in-package #:snowgrave)

(defun body-parts (body)
  (let ((prefix nil) (doc-seen nil))
    (loop
      (cond
        ((and (consp (first body)) (eq (caar body) 'declare))
         (push (pop body) prefix))
        ((and (not doc-seen) (stringp (first body)) (rest body))
         (setf doc-seen t)
         (push (pop body) prefix))
        (t (return))))
    (values (nreverse prefix) body)))

(defun read-source (source)
  (unless (and (listp source) (member (first source) '(:forms :files)))
    (unsupported :source-unit "Expected (:FORMS forms) or (:FILES pathnames...)."))
  (copy-source-graph
   (ecase (first source)
     (:forms (second source))
     (:files
      (let ((*package* *package*) (*read-eval* nil) (forms nil))
        (dolist (path (rest source))
          (with-open-file (stream path)
            (loop for form = (read stream nil stream) until (eq form stream)
                  do (case (and (consp form) (first form))
                       (in-package (setf *package* (or (find-package (second form))
                                                     (unsupported :source-package "Unknown package ~S." (second form)))))
                       (defpackage (unsupported :source-package "Create source packages before closing."))
                       (otherwise (push form forms))))))
        (nreverse forms))))))

(defun method-parts (form)
  (let ((tail (cddr form)) (qualifiers nil))
    (loop while (and tail (not (listp (first tail)))) do (push (pop tail) qualifiers))
    (values (nreverse qualifiers) (first tail) (rest tail))))

(defun map-class-definition (form name-function slot-option-function)
  "Map class bindings and slot options, treating defaults as initforms."
  (destructuring-bind (operator name supers slots &rest options) form
    `(,operator ,(funcall name-function name) ,(mapcar name-function supers)
       ,(mapcar (lambda (slot)
                  (if (symbolp slot) slot
                      (cons (first slot)
                            (loop for (key value) on (rest slot) by #'cddr
                                  append (list key (funcall slot-option-function key value))))))
                slots)
       ,@(mapcar (lambda (option)
                   (if (eq (first option) :default-initargs)
                       (cons :default-initargs
                             (loop for (key value) on (rest option) by #'cddr
                                   append (list key (funcall slot-option-function :initform value))))
                       option))
                 options))))

(defparameter *standard-optimize-qualities*
  '(speed safety debug space compilation-speed))

(defun valid-optimize-spec-item-p (item)
  (or (member item *standard-optimize-qualities* :test #'eq)
      (and (consp item)
           (member (first item) *standard-optimize-qualities* :test #'eq)
           (consp (cdr item))
           (null (cddr item))
           (typep (second item) '(integer 0 3)))))

(defun validate-declaim-form (form)
  (unless (and (listp form) (ignore-errors (list-length form)) (rest form))
    (unsupported :definition "Empty or improper DECLAIM form ~S." form))
  (dolist (spec (rest form))
    (unless (and (consp spec) (ignore-errors (list-length spec)))
      (unsupported :definition "Invalid DECLAIM specifier ~S." spec))
    (case (first spec)
      ((inline notinline)
       (unless (and (rest spec) (every #'function-name-p (rest spec)))
         (unsupported :definition "Invalid DECLAIM ~S specifier ~S." (first spec) spec)))
      (optimize
       (unless (every #'valid-optimize-spec-item-p (rest spec))
         (unsupported :definition "Invalid DECLAIM OPTIMIZE specifier ~S." spec)))
      (ftype
       (unless (and (>= (length spec) 3) (every #'function-name-p (cddr spec)))
         (unsupported :definition "Invalid DECLAIM FTYPE specifier ~S." spec)))
      (otherwise
       (unsupported :definition "Unsupported DECLAIM specifier ~S." spec)))))

(defun declaim-owned-name-p (build name)
  (source-function-p build name))

(defun validate-declaim-targets (build)
  (dolist (form (build-forms build))
    (when (eq (first form) 'declaim)
      (dolist (spec (rest form))
        (case (first spec)
          ((inline notinline)
           (dolist (name (rest spec))
             (unless (declaim-owned-name-p build name)
               (unsupported :definition "DECLAIM ~S target ~S is not source-owned." (first spec) name))))
          (ftype
           (dolist (name (cddr spec))
             (unless (declaim-owned-name-p build name)
               (unsupported :definition "DECLAIM FTYPE target ~S is not source-owned." name)))))))))

(defun build-optimize-declarations (build)
  ;; Scope top-level (DECLAIM (OPTIMIZE ...)) lexically onto owned definitions
  ;; so closing never mutates the host Lisp's global compiler policy.
  (let ((specs nil))
    (dolist (form (build-forms build))
      (when (eq (first form) 'declaim)
        (dolist (spec (rest form))
          (when (eq (first spec) 'optimize)
            (push spec specs)))))
    (when specs
      (list (cons 'declare (nreverse specs))))))

(defun rewrite-declaim-name (build name phase)
  (unless (declaim-owned-name-p build name)
    (unsupported :definition "DECLAIM target ~S is not source-owned." name))
  (mapped-function-name build name phase))

(defun rewrite-declaim-definition (build form phase)
  (let ((specs nil))
    (dolist (spec (rest form))
      (case (first spec)
        ((inline notinline)
         (push (cons (first spec)
                     (mapcar (lambda (name) (rewrite-declaim-name build name phase))
                             (rest spec)))
               specs))
        (ftype
         (push (list* 'ftype (rewrite-type build (second spec) phase)
                      (mapcar (lambda (name) (rewrite-declaim-name build name phase))
                              (cddr spec)))
               specs))
        ;; OPTIMIZE is scoped lexically onto emitted definitions (BUILD-OPTIMIZE-DECLARATIONS).
        (optimize nil)
        (otherwise (unsupported :definition "Unsupported DECLAIM specifier ~S." spec))))
    (when specs
      (cons 'declaim (nreverse specs)))))

(defvar *captured-macro-function* nil)

(defparameter *pure-constant-operators*
  '(+ - * / 1+ 1- ash logior logand logxor lognot logandc1 logandc2
    expt mod rem floor ceiling truncate round min max byte))

(defun evaluate-pure-constant (form constants)
  "Evaluate a side-effect-free constant expression using unit constants first, then host constants."
  (labels ((eval-expr (node)
             (cond
               ((or (numberp node) (characterp node) (stringp node) (keywordp node)
                    (member node '(t nil)))
                (values node t))
               ((symbolp node)
                (let ((entry (assoc node constants :test #'eq)))
                  (cond (entry (values (cdr entry) t))
                        ((and (constantp node) (boundp node))
                         (values (symbol-value node) t))
                        (t (values nil nil)))))
               ((quoted node)
                (values (second node) t))
               ((and (consp node) (symbolp (first node))
                     (member (first node) *pure-constant-operators* :test #'eq))
                (let ((args nil))
                  (dolist (arg (rest node)
                           (handler-case (values (apply (first node) (nreverse args)) t)
                             (error () (values nil nil))))
                    (multiple-value-bind (val ok) (eval-expr arg)
                      (unless ok (return-from eval-expr (values nil nil)))
                      (push val args)))))
               (t (values nil nil)))))
    (eval-expr form)))

(defun compile-unit-macro (name lambda-list body prior-macros constants helpers)
  "Compile a unit-owned DEFMACRO into an isolated expander without mutating host macro bindings."
  (let ((*captured-macro-function* nil)
        (capture (gensym "CAPTURE-MACRO"))
        (const-bindings (loop for (cname . cval) in constants
                              unless (constantp cname)
                                collect `(,cname ',cval)))
        (helper-defs (reverse helpers)))
    (labels ((wrap-macros (remaining inner)
               (if (null remaining)
                   inner
                   (destructuring-bind (mname mll . mbody) (first remaining)
                     `(macrolet ((,mname ,mll ,@mbody))
                        ,(wrap-macros (rest remaining) inner))))))
      (let* ((core (wrap-macros (reverse prior-macros)
                                `(macrolet ((,name ,lambda-list ,@body)
                                            (,capture (&environment env)
                                              (setf *captured-macro-function* (macro-function ',name env))
                                              nil))
                                   (,capture))))
             (with-helpers (if helper-defs `(labels ,helper-defs ,core) core))
             (wrapped (if const-bindings `(symbol-macrolet ,const-bindings ,with-helpers) with-helpers)))
        (compile-definition wrapped)))
    (or *captured-macro-function*
        (unsupported :definition "Could not capture macro expander for ~S." name))))

(defparameter *core-top-level-operators*
  '(define-method-combination defclass defstruct define-condition deftype
    defgeneric defmethod defun defvar defparameter defconstant declaim))

(defun expand-owned-source (build)
  "Flatten top-level PROGN/LOCALLY/EVAL-WHEN, compile unit-owned DEFMACROs, and expand top-level macro calls."
  (let ((forms (build-forms build))
        (result nil))
    (unless (and forms (ignore-errors (list-length forms)))
      (unsupported :source-sequence "Source must be a finite nonempty ordered list."))
    (labels ((register-macro (form)
               (unless (and (>= (length form) 3) (symbolp (second form)) (listp (third form)))
                 (unsupported :definition "Invalid DEFMACRO ~S." form))
               (let ((name (second form))
                     (lambda-list (third form))
                     (body (cdddr form)))
                 (when (eq (symbol-package name) (find-package :cl))
                   (unsupported :standard-definition "Cannot replace standard definition ~S." name))
                 (when (assoc name (build-macros build) :test #'eq)
                   (unsupported :redefinition "Repeated source definitions require a new unit."))
                 (let ((expander (compile-unit-macro name lambda-list body
                                                     (build-macros build)
                                                     (build-macro-constants build)
                                                     (build-macro-helpers build))))
                   (push (cons name expander) (build-macro-expanders build))
                   (push (list* name lambda-list body) (build-macros build)))))
             (register-compile-helper (form)
               (when (and (>= (length form) 3) (symbolp (second form)) (listp (third form)))
                 (let ((entry (list* (second form) (third form) (cdddr form))))
                   (setf (build-macro-helpers build)
                         (cons entry (remove (second form) (build-macro-helpers build) :key #'first :test #'eq))))))
             (process (form compile-only-p &optional (depth 0))
               (when (> depth 64)
                 (unsupported :definition "Cyclic or excessively nested macro expansion for ~S."
                              (if (consp form) (first form) form)))
               (cond
                 ((not (consp form))
                  (unless compile-only-p (push form result)))
                 ((eq (first form) 'progn)
                  (dolist (sub (rest form)) (process sub compile-only-p depth)))
                 ((eq (first form) 'locally)
                  (multiple-value-bind (prefix executable) (body-parts (rest form))
                    (declare (ignore prefix))
                    (dolist (sub executable) (process sub compile-only-p depth))))
                 ((eq (first form) 'eval-when)
                  (unless (and (consp (rest form)) (listp (second form)))
                    (unsupported :definition "Invalid EVAL-WHEN ~S." form))
                  (let* ((situations (second form))
                         (runtime-p (and (not compile-only-p)
                                         (intersection situations '(:load-toplevel load :execute eval))))
                         (compile-p (intersection situations '(:compile-toplevel compile))))
                    (cond ((and runtime-p compile-p)
                           (dolist (sub (cddr form))
                             (when (and (consp sub) (eq (first sub) 'defun))
                               (register-compile-helper sub))
                             (process sub nil depth)))
                          (runtime-p (dolist (sub (cddr form)) (process sub nil depth)))
                          (compile-p (dolist (sub (cddr form)) (process sub t depth))))))
                 ((eq (first form) 'defmacro)
                  (register-macro form))
                 ((eq (first form) 'export)
                  ;; Top-level EXPORT is package metadata, not a runtime definition.
                  nil)
                 ((and compile-only-p (eq (first form) 'defun))
                  (register-compile-helper form))
                 ((and compile-only-p (eq (first form) 'defconstant))
                  (when (and (symbolp (second form)) (cddr form))
                    (multiple-value-bind (val ok)
                        (evaluate-pure-constant (third form) (build-macro-constants build))
                      (when ok
                        (push (cons (second form) val) (build-macro-constants build))))))
                 (compile-only-p
                  nil)
                 ((member (first form) *core-top-level-operators* :test #'eq)
                  (when (and (eq (first form) 'defconstant) (symbolp (second form)) (cddr form))
                    (multiple-value-bind (val ok)
                        (evaluate-pure-constant (third form) (build-macro-constants build))
                      (when ok
                        (push (cons (second form) val) (build-macro-constants build)))))
                  (push form result))
                 ((and (symbolp (first form)) (not (special-operator-p (first form))))
                  (let ((expander (or (cdr (assoc (first form) (build-macro-expanders build) :test #'eq))
                                      (macro-function (first form)))))
                    (if expander
                        (process (funcall expander form nil) nil (1+ depth))
                        (push form result))))
                 (t (push form result)))))
      (dolist (form forms) (process form nil 0)))
    (setf (build-forms build) (nreverse result))
    build))

(defun index-source (build)
  (let ((forms (build-forms build)))
    (unless (and forms (ignore-errors (list-length forms)))
      (unsupported :source-sequence "Source must be a finite nonempty ordered list."))
    (dolist (form forms)
      (unless (consp form)
        (unsupported :definition "Invalid definition ~S." form))
      (cond
        ((eq (first form) 'declaim)
         (validate-declaim-form form))
        ((eq (first form) 'defstruct)
         (register-source-struct build form))
        (t
         (unless (function-name-p (second form))
           (unsupported :definition "Invalid definition ~S." form))
         (case (first form)
           (define-method-combination
            (when (and (cddr form) (listp (third form)))
              (unsupported :method-combination "Long-form method combination ~S needs a source producer." (second form)))
            (unless (and (symbolp (second form)) (evenp (length (cddr form)))
                         (loop for (key) on (cddr form) by #'cddr
                               always (member key '(:operator :identity-with-one-argument :documentation))))
              (unsupported :method-combination "Invalid short method combination ~S." (second form))))
           (defclass
            (push (second form) (build-classes build))
            (dolist (slot (fourth form))
              (when (consp slot)
                (loop for (key value) on (rest slot) by #'cddr
                      do (case key
                           (:reader (pushnew value (build-generics build) :test #'equal))
                           (:writer (pushnew value (build-generics build) :test #'equal))
                           (:accessor (pushnew value (build-generics build) :test #'equal)
                                      (pushnew (list 'setf value) (build-generics build) :test #'equal)))))))
           (define-condition
            (unless (and (symbolp (second form)) (listp (third form)) (listp (fourth form)))
              (unsupported :definition "Invalid DEFINE-CONDITION ~S." form))
            (push (second form) (build-conditions build))
            (dolist (slot (fourth form))
              (when (consp slot)
                (loop for (key value) on (rest slot) by #'cddr
                      do (case key
                           (:reader (pushnew value (build-condition-accessors build) :test #'equal))
                           (:writer (pushnew value (build-condition-accessors build) :test #'equal))
                           (:accessor (pushnew value (build-condition-accessors build) :test #'equal)
                                      (pushnew (list 'setf value) (build-condition-accessors build) :test #'equal)))))))
           (deftype
            (unless (and (symbolp (second form)) (listp (third form)))
              (unsupported :definition "Invalid DEFTYPE ~S." form))
            (push (second form) (build-types build)))
           (defgeneric (pushnew (second form) (build-generics build) :test #'equal))
           (defmethod (push form (build-method-sources build))
                      (unless (eq (second form) 'initialize-instance)
                        (pushnew (second form) (build-generics build) :test #'equal)))
           (defun (push (second form) (build-functions build)))
           ((defvar defparameter defconstant)
            (push (second form) (build-globals build))
            (setf (gethash (second form) (build-global-set build)) t)
            (when (eq (first form) 'defconstant)
              (push (second form) (build-constants build))
              (setf (gethash (second form) (build-constant-set build)) t)))
           (otherwise (unsupported :definition "Unsupported top-level form ~S." (first form)))))))
    (setf (build-classes build) (nreverse (build-classes build))
          (build-structs build) (nreverse (build-structs build))
          (build-struct-accessors build) (nreverse (build-struct-accessors build))
          (build-struct-constructors build) (nreverse (build-struct-constructors build))
          (build-struct-predicates build) (nreverse (build-struct-predicates build))
          (build-struct-copiers build) (nreverse (build-struct-copiers build))
          (build-conditions build) (nreverse (build-conditions build))
          (build-condition-accessors build) (nreverse (build-condition-accessors build))
          (build-types build) (nreverse (build-types build))
          (build-functions build) (nreverse (build-functions build))
          (build-generics build) (nreverse (build-generics build))
          (build-method-sources build) (nreverse (build-method-sources build)))
    (dolist (fn (append (build-functions build) (build-generics build)
                        (build-condition-accessors build)
                        (build-struct-constructors build)
                        (build-struct-predicates build)
                        (build-struct-copiers build)))
      (setf (gethash fn (build-function-set build)) t))
    (dolist (names (list (append (build-classes build) (build-structs build))
                         (build-conditions build) (build-types build)
                         (build-functions build) (build-globals build)
                         (append (build-functions build) (build-generics build)
                                 (build-condition-accessors build)
                                 (build-struct-constructors build)
                                 (build-struct-predicates build)
                                 (build-struct-copiers build)
                                 (build-struct-accessors build)
                                 (mapcar #'first (build-macros build)))
                         (loop for form in forms when (eq (first form) 'define-method-combination)
                               collect (second form))))
      (unless (= (length names) (length (remove-duplicates names :test #'equal)))
        (unsupported :redefinition "Repeated source definitions require a new unit.")))
    (dolist (name (append (build-classes build) (build-conditions build)
                         (build-condition-accessors build) (build-types build)
                         (build-functions build) (build-generics build)
                         (loop for form in forms when (eq (first form) 'define-method-combination)
                               collect (second form))))
      (when (and (symbolp name) (eq (symbol-package name) (find-package :cl))
                 (not (member name '(initialize-instance shared-initialize))))
        (unsupported :standard-definition "Cannot replace standard definition ~S." name))
      (open-name build name)
      (closed-name build name))))

(defun rewrite-condition-definition (build form phase)
  (destructuring-bind (operator name parents slots &rest options) form
    `(,operator ,(mapped-name build name phase)
       ,(mapcar (lambda (parent)
                  (if (source-condition-p build parent) (mapped-name build parent phase) parent))
                parents)
       ,(mapcar (lambda (slot)
                  (if (symbolp slot) slot
                      (cons (first slot)
                            (loop for (key value) on (rest slot) by #'cddr
                                  append (list key
                                               (case key
                                                 ((:reader :writer :accessor)
                                                  (mapped-name build value phase))
                                                 (:initform (rewrite-form build value phase))
                                                 (:type (rewrite-type build value phase))
                                                 (otherwise value)))))))
                slots)
       ,@(mapcar (lambda (option)
                   (case (first option)
                     (:default-initargs
                      (cons :default-initargs
                            (loop for (key value) on (rest option) by #'cddr
                                  append (list key (rewrite-form build value phase)))))
                     (:report
                      (let ((spec (second option)))
                        (list :report
                              (cond ((stringp spec) spec)
                                    ((symbolp spec) (resolve-ordinary-function build spec phase nil))
                                    ((and (consp spec) (eq (first spec) 'lambda))
                                     (rewrite-form build spec phase))
                                    (t (unsupported :definition "Invalid :REPORT option ~S." option))))))
                     (otherwise option)))
                 options))))

(defun rewrite-type-body-form (build form phase)
  "Rewrite a DEFTYPE body expression without pooling into runtime %LITERALS
(so standalone COMPILE-FILE can expand DEFTYPEs at compile time)."
  (cond
    ((quoted form) `',(rewrite-type build (second form) phase))
    ((and (consp form) (member (first form) '(list list* cons)))
     (cons (first form)
           (mapcar (lambda (part) (rewrite-type-body-form build part phase)) (rest form))))
    ((and (consp form) (symbolp (first form))
          (not (special-operator-p (first form)))
          (or (cdr (assoc (first form) *unit-macro-expanders* :test #'eq))
              (macro-function (first form))))
     (let ((expander (or (cdr (assoc (first form) *unit-macro-expanders* :test #'eq))
                         (macro-function (first form)))))
       (rewrite-type-body-form build (funcall expander form nil) phase)))
    ((consp form)
     ;; Preserve general compile-time expander expressions while mapping owned types/constants.
     (mapcar (lambda (part) (rewrite-type-body-form build part phase)) form))
    ((source-constant-p build form)
     (mapped-name build form phase))
    (t form)))

(defun rewrite-type-definition (build form phase)
  (destructuring-bind (operator name lambda-list &rest body) form
    (multiple-value-bind (prefix executable) (body-parts body)
      `(,operator ,(mapped-name build name phase) ,lambda-list
         ,@prefix
         ,@(mapcar (lambda (expr) (rewrite-type-body-form build expr phase)) executable)))))

(defun open-definition (build form)
  (case (first form)
    (defstruct (rewrite-struct-definition build form :open))
    (defclass
     (map-class-definition
      form (lambda (name) (if (source-class-p build name) (open-name build name) name))
      (lambda (key value)
        (case key
          ((:reader :writer :accessor) (open-name build value))
          (:initform (rewrite-form build value :open))
          (:type (rewrite-type build value :open))
          (otherwise value)))))
    (define-condition (rewrite-condition-definition build form :open))
    (deftype (rewrite-type-definition build form :open))
    (declaim (rewrite-declaim-definition build form :open))
    (defgeneric
     `(closer-mop:defgeneric ,(open-name build (second form)) ,(third form)
        ,@(mapcar (lambda (option)
                    (if (eq (first option) :method-combination)
                        (cons :method-combination (open-method-combination build (second form)))
                        option))
                  (cdddr form))
        ,@(unless (assoc :generic-function-class (cdddr form))
            '((:generic-function-class closer-mop:standard-generic-function)))
        ,@(unless (assoc :method-class (cdddr form))
            '((:method-class closer-mop:standard-method)))))
    (defmethod
     (let ((name (second form)))
       ;; Owned INITIALIZE-INSTANCE :BEFORE/:AFTER methods are lowered directly
       ;; into closed record constructors; never install methods on global
       ;; CL:INITIALIZE-INSTANCE in the host image.
       (unless (eq name 'initialize-instance)
         (multiple-value-bind (qualifiers lambda-list body) (method-parts form)
           (multiple-value-bind (prefix executable) (body-parts body)
             `(closer-mop:defmethod ,(if (eq name 'shared-initialize) name (open-name build name))
                  ,@qualifiers
                  ,(mapcar (lambda (item)
                             (if (and (consp item)
                                      (or (source-class-p build (second item))
                                          (source-struct-class-p build (second item))))
                                 (list (first item) (open-name build (second item))) item))
                           lambda-list)
                ,@(cddr (rewrite-form build `(lambda ,(ordinary-method-lambda-list lambda-list)
                                               ,@(build-optimize-declarations build)
                                               ,@prefix
                                               ,(source-block-form name executable))
                                      :open))))))))
    (defun
     (multiple-value-bind (prefix executable) (body-parts (cdddr form))
       (let ((lambda-form (rewrite-form build `(lambda ,(third form)
                                                 ,@(build-optimize-declarations build)
                                                 ,@prefix
                                                 ,@executable)
                                        :open)))
         (list* 'defun (open-name build (second form)) (rest lambda-form)))))
    ((defvar defparameter defconstant)
     (list* (first form) (open-name build (second form))
            (when (cddr form) (cons (rewrite-form build (third form) :open) (cdddr form)))))))
