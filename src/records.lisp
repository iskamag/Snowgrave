(in-package #:snowgrave)

;;; The MOP supplies effective slots and precedence. Runtime instances are
;;; ordinary structures; the compiler descriptions below never enter them.

(defconstant +record-bound-word-bits+ 60)

(defstruct slot-description
  name field index type storage-type storage-initform initargs initform initform-p
  (metaclass 'closer-mop:standard-effective-slot-definition)
  (bound-accessor nil) (bound-bit nil) (immutable-p nil :type boolean))
(defstruct class-description
  name type allocator constructor predicate (metaclass 'standard-class)
  (bound-accessors nil) slots cpl defaults)

(defun find-record-class (build name)
  (find name (build-layouts build) :key #'class-description-name :test #'eq))

(defun record-make-instance-name (build phase)
  (if (eq phase :closed)
      (let ((package (build-output-package build)))
        (shadow "MAKE-INSTANCE" package)
        (intern "MAKE-INSTANCE" package))
      (open-name build '%make-instance)))

(defun condition-resolver-form (build phase)
  (let ((datum (gensym "DATUM")))
    `(defun ,(mapped-name build '%resolve-condition-designator phase) (,datum)
       (case ,datum
         ,@(loop for condition in (build-conditions build)
                 collect `((,condition) ',(mapped-name build condition phase)))
         (otherwise ,datum)))))

(defun has-owned-types-p (build)
  (or (build-classes build) (build-structs build) (build-conditions build) (build-types build)))

(defun deftype-accepts-zero-args-p (build name)
  (let ((form (find-source-definition build 'deftype name)))
    (when form
      (let ((ll (third form)) (skip-next nil))
        (dolist (item ll t)
          (cond (skip-next (setf skip-next nil))
                ((member item '(&whole &environment)) (setf skip-next t))
                ((member item '(&optional &rest &body &key &allow-other-keys &aux))
                 (return t))
                (t (return nil))))))))

(defun emit-open-record-helpers (build)
  "Keep stage-one construction and dynamic TYPEP in its isolated CLOS namespace."
  (when (build-conditions build)
    (compile-definition (condition-resolver-form build :open)))
  (when (has-owned-types-p build)
    (let ((object (gensym "OBJECT")) (type (gensym "TYPE")) (env (gensym "ENV"))
          (head (gensym "HEAD")) (part (gensym "PART")) (mapped (gensym "MAPPED"))
          (type-registry (open-name build '%source-type-names))
          (resolver (open-name build '%resolve-open-type)))
      (compile-definition
       `(defparameter ,type-registry
          ',(append (loop for c in (build-classes build) collect (cons c (open-name build c)))
                    (loop for s in (build-structs build)
                          when (source-struct-class-p build s)
                            collect (cons s (open-name build s)))
                    (loop for c in (build-conditions build) collect (cons c (open-name build c)))
                    (loop for c in (build-types build) collect (cons c (open-name build c))))))
      (compile-definition
       `(defun ,resolver (,type)
          (labels ((,resolver (,type)
                     (cond ((symbolp ,type)
                            (or (cdr (assoc ,type ,type-registry :test #'eq)) ,type))
                           ((consp ,type)
                            (let ((,head (first ,type)))
                              (cond ((member ,head '(member eql integer rational real float short-float
                                                     single-float double-float long-float signed-byte
                                                     unsigned-byte mod satisfies))
                                     ,type)
                                    ((member ,head '(array simple-array vector))
                                     (if (rest ,type)
                                         (list* ,head
                                                (if (eq (second ,type) '*) '* (,resolver (second ,type)))
                                                (cddr ,type))
                                         ,type))
                                    (t
                                     (let ((,mapped (if (symbolp ,head)
                                                        (or (cdr (assoc ,head ,type-registry :test #'eq)) ,head)
                                                        ,head)))
                                       (cons ,mapped
                                             (mapcar (lambda (,part)
                                                       (if (or (eq ,part '*) (numberp ,part) (keywordp ,part))
                                                           ,part (,resolver ,part)))
                                                     (rest ,type))))))))
                           (t ,type))))
            (,resolver ,type))))
      (compile-definition
       `(defun ,(open-name build '%record-typep) (,object ,type &optional ,env)
          (let ((,mapped (,resolver ,type)))
            (if ,env (typep ,object ,mapped ,env) (typep ,object ,mapped)))))))
  (when (build-classes build)
    (let ((class (gensym "CLASS")) (initargs (gensym "INITARGS"))
          (binding (gensym "BINDING")) (target (gensym "TARGET"))
          (registry (open-name build '%source-class-names)))
      (compile-definition `(defparameter ,registry
          ',(loop for source-class in (build-classes build)
                  collect (cons source-class (open-name build source-class)))))
      (compile-definition `(defun ,(record-make-instance-name build :open) (,class &rest ,initargs)
          (let ((,target
                  (if (symbolp ,class)
                      (let ((,binding (assoc ,class ,registry :test #'eq)))
                        (cond (,binding (find-class (cdr ,binding)))
                              ((member ,class ,registry :key #'cdr :test #'eq)
                               (find-class ,class))
                              (t (error 'simple-error :format-control "No owned class named ~S."
                                        :format-arguments (list ,class)))))
                      ,class)))
            (apply #'make-instance ,target ,initargs)))))))

(defun source-class-for-metaobject (build class)
  (find-if (lambda (name) (eq class (find-class (open-name build name) nil)))
           (build-classes build)))

(defun source-slot-initform (build precedence slot-name)
  (dolist (name precedence (values nil nil))
    (let* ((form (find-source-definition build 'defclass name))
           (slot (find slot-name (fourth form)
                       :key (lambda (slot) (if (consp slot) (first slot) slot)))))
      (when (and (consp slot)
                 (loop for (key) on (rest slot) by #'cddr thereis (eq key :initform)))
        (return (values (getf (rest slot) :initform) t))))))

(defun source-default-initarg (build precedence key)
  (dolist (name precedence)
    (let ((options (rest (assoc :default-initargs (cddddr (find-source-definition build 'defclass name))))))
      (when (loop for tail on options by #'cddr thereis (eq (first tail) key))
        (return-from source-default-initarg (getf options key)))))
  (unsupported :default-initarg-source "No owned initializer for default initarg ~S." key))

(defun restore-record-type (build type)
  (cond ((symbolp type)
         (or (find-if (lambda (name) (eq type (open-name build name)))
                      (build-classes build))
             (find-if (lambda (name) (eq type (open-name build name)))
                      (build-structs build))
             (find-if (lambda (name) (eq type (open-name build name)))
                      (build-conditions build))
             (find-if (lambda (name) (eq type (open-name build name)))
                      (build-types build))
             type))
        ((and (consp type) (member (first type) '(member eql satisfies))) type)
        ((consp type) (mapcar (lambda (part) (restore-record-type build part)) type))
        (t type)))

(defun record-slot-type-supported-p (build type)
  ;; A SATISFIES predicate or ambient user DEFTYPE would create a second
  ;; untracked call/expansion boundary. Keep the initial storage contract
  ;; to native types and logical class predicates.
  (when (representation-sensitive-type-p type)
    (return-from record-slot-type-supported-p nil))
  (cond ((symbolp type)
         (or (member type (build-classes build))
             (source-struct-p build type)
             (member type (build-conditions build))
             (member type (build-types build))
             (eq (symbol-package type) (find-package :common-lisp))))
        ((and (consp type) (member (first type) '(and or not)))
         (every (lambda (part) (record-slot-type-supported-p build part)) (rest type)))
        ((and (consp type) (member (first type) '(member eql)))
         (every (lambda (part) (or (symbolp part) (numberp part) (characterp part))) (rest type)))
        ((and (consp type) (member (first type) (build-types build)))
         t)
        ((and (consp type)
              (member (first type) '(integer rational real float short-float single-float
                                    double-float long-float signed-byte unsigned-byte mod
                                    complex array simple-array vector simple-vector
                                    bit-vector simple-bit-vector string simple-string
                                    base-string simple-base-string cons)))
         (labels ((native-component-p (part)
                    (cond ((member part (build-classes build)) nil)
                          ((source-struct-p build part) t)
                          ((member part (build-types build)) t)
                          ((member part (build-conditions build)) t)
                          ((consp part) (and (native-component-p (car part))
                                             (native-component-p (cdr part))))
                          ((symbolp part) (or (eq (symbol-package part) (find-package :common-lisp))
                                             (keywordp part)))
                          (t (or (numberp part) (characterp part))))))
           (every #'native-component-p (rest type))))
        (t nil)))

(defstruct record-init-method
  qualifier specializer helper-name shape form)

(defun contains-next-method-ref-p (form)
  (cond ((atom form) nil)
        ((eq (first form) 'quote) nil)
        ((member (first form) '(call-next-method next-method-p)) t)
        ((and (eq (first form) 'function)
              (member (second form) '(call-next-method next-method-p)))
         t)
        (t (some #'contains-next-method-ref-p form))))

(defun init-method-specializer (lambda-list)
  (let ((first (first lambda-list)))
    (if (consp first) (second first) t)))

(defun validate-record-protocol (build)
  ;; Stock allocation/reinitialization/slot-miss protocols stay closed, while
  ;; owned INITIALIZE-INSTANCE :BEFORE and :AFTER methods lower directly into
  ;; closed record constructors in ANSI CL CPL order.
  (dolist (form (build-method-sources build))
    (let ((name (second form)))
      (cond
        ((eq name 'initialize-instance)
         (multiple-value-bind (qualifiers lambda-list body) (method-parts form)
           (let* ((shape (method-lambda-shape (ordinary-method-lambda-list lambda-list)))
                  (spec (and (= (length (lambda-shape-required shape)) 1)
                             (init-method-specializer lambda-list))))
             (unless (and (member qualifiers '((:before) (:after)) :test #'equal)
                          (= (length (lambda-shape-required shape)) 1)
                          (null (lambda-shape-optional shape))
                          (symbolp spec)
                          (or (member spec '(t standard-object))
                              (source-class-p build spec))
                          (not (contains-next-method-ref-p body)))
               (unsupported :custom-record-protocol
                            "Only INITIALIZE-INSTANCE :BEFORE/:AFTER methods on owned classes are supported: ~S."
                            form)))))
        ((member name '(make-instance allocate-instance
                        shared-initialize reinitialize-instance
                        slot-missing slot-unbound))
         (unsupported :custom-record-protocol
                      "The initial record implementation requires stock ~S behavior." name))))))

(defun collect-record-init-methods (build)
  (let ((methods nil))
    (dolist (form (build-method-sources build))
      (when (eq (second form) 'initialize-instance)
        (multiple-value-bind (qualifiers lambda-list body) (method-parts form)
          (declare (ignore body))
          (let* ((qualifier (first qualifiers))
                 (spec (init-method-specializer lambda-list))
                 (shape (method-lambda-shape (ordinary-method-lambda-list lambda-list))))
            ;; Later definition for the same (qualifier, specializer) replaces earlier,
            ;; matching ANSI CL DEFMETHOD semantics.
            (setf methods
                  (delete-if (lambda (m)
                               (and (eq (record-init-method-qualifier m) qualifier)
                                    (eq (record-init-method-specializer m) spec)))
                             methods))
            (push (make-record-init-method
                   :qualifier qualifier
                   :specializer spec
                   :helper-name (fresh-name build (if (eq qualifier :before) "INIT-BEFORE" "INIT-AFTER"))
                   :shape shape
                   :form form)
                  methods)))))
    (nreverse methods)))

(defun applicable-init-methods (init-methods description qualifier)
  (let* ((cpl (append (class-description-cpl description) '(standard-object t)))
         (matching (remove-if-not
                    (lambda (m)
                      (and (eq (record-init-method-qualifier m) qualifier)
                           (member (record-init-method-specializer m) cpl :test #'eq)))
                    init-methods)))
    (sort (copy-list matching)
          (if (eq qualifier :before) #'< #'>)
          :key (lambda (m) (position (record-init-method-specializer m) cpl :test #'eq)))))

(defun has-before-init-method-p (build description)
  (let ((cpl (append (class-description-cpl description) '(standard-object t))))
    (some (lambda (form)
            (and (eq (second form) 'initialize-instance)
                 (multiple-value-bind (qualifiers lambda-list body) (method-parts form)
                   (declare (ignore body))
                   (and (equal qualifiers '(:before))
                        (member (init-method-specializer lambda-list) cpl :test #'eq)))))
          (build-method-sources build))))

(defun %finalize-class-if-needed (class)
  (unless (closer-mop:class-finalized-p class)
    (closer-mop:finalize-inheritance class))
  class)

(defun %method-applicable-to-classes-p (method classes)
  (let ((specializers (closer-mop:method-specializers method)))
    (and (= (length specializers) (length classes))
         (every (lambda (spec cls)
                  (and (not (typep spec 'closer-mop:eql-specializer))
                       (member spec (closer-mop:class-precedence-list
                                     (%finalize-class-if-needed cls))
                               :test #'eq)))
                specializers classes))))

(defun %method-has-matching-eql-specializer-p (method targets)
  (some (lambda (spec)
          (and (typep spec 'closer-mop:eql-specializer)
               (member (closer-mop:eql-specializer-object spec) targets :test #'eq)))
        (closer-mop:method-specializers method)))

(defun %stock-gf-protocol-p (gf stock-classes custom-classes eql-targets)
  (every (lambda (method)
           (and (not (%method-has-matching-eql-specializer-p method eql-targets))
                (eq (not (null (%method-applicable-to-classes-p method stock-classes)))
                    (not (null (%method-applicable-to-classes-p method custom-classes))))))
         (closer-mop:generic-function-methods gf)))

(defun %stock-metaclass-p (class source-name)
  (let* ((meta (class-of class))
         (std-meta (find-class 'standard-class))
         (std-obj (find-class 'standard-object))
         (t-class (find-class t)))
    (and (subtypep meta std-meta)
         (progn
           (%finalize-class-if-needed class)
           (or (eq meta std-meta)
               (let ((targets (list class meta source-name (class-name class))))
                 (and (%stock-gf-protocol-p #'allocate-instance
                                            (list std-meta) (list meta) targets)
                      (%stock-gf-protocol-p #'make-instance
                                            (list std-meta) (list meta) targets)
                      (%stock-gf-protocol-p #'slot-unbound
                                            (list std-meta std-obj t-class)
                                            (list meta class t-class) targets)
                      (%stock-gf-protocol-p #'slot-missing
                                            (list std-meta std-obj t-class t-class)
                                            (list meta class t-class t-class) targets))))))))

(defun %stock-slot-protocol-p (class slot)
  (let* ((meta (class-of class))
         (slot-meta (class-of slot))
         (std-meta (find-class 'standard-class))
         (std-obj (find-class 'standard-object))
         (std-slot (find-class 'closer-mop:standard-effective-slot-definition))
         (t-class (find-class t)))
    (and (subtypep slot-meta std-slot)
         (or (and (eq meta std-meta) (eq slot-meta std-slot))
             (let ((targets (list class meta slot slot-meta)))
               (and (%stock-gf-protocol-p #'closer-mop:slot-value-using-class
                                          (list std-meta std-obj std-slot)
                                          (list meta class slot-meta) targets)
                    (%stock-gf-protocol-p (fdefinition '(setf closer-mop:slot-value-using-class))
                                          (list t-class std-meta std-obj std-slot)
                                          (list t-class meta class slot-meta) targets)
                    (%stock-gf-protocol-p #'closer-mop:slot-boundp-using-class
                                          (list std-meta std-obj std-slot)
                                          (list meta class slot-meta) targets)
                    (%stock-gf-protocol-p #'closer-mop:slot-makunbound-using-class
                                          (list std-meta std-obj std-slot)
                                          (list meta class slot-meta) targets)))))))

(defun prepare-slot-description (build class class-name precedence slot index)
  (let ((name (closer-mop:slot-definition-name slot))
        (type (restore-record-type build (closer-mop:slot-definition-type slot))))
    (unless (%stock-slot-protocol-p class slot)
      (unsupported :slot-metaclass "Slot ~S of ~S requires a stock slot-access protocol."
                   name class-name))
    (unless (eq (closer-mop:slot-definition-allocation slot) :instance)
      (unsupported :class-slot "Class slot ~S in ~S needs shared storage." name class-name))
    (unless (record-slot-type-supported-p build type)
      (unsupported :slot-type "Slot ~S in ~S has unsupported type ~S." name class-name type))
    (multiple-value-bind (initform presentp) (source-slot-initform build precedence name)
      (make-slot-description
       :name name :field (fresh-name build "RECORD-FIELD") :index index :type type
       :metaclass (class-name (class-of slot))
       :initargs (copy-list (closer-mop:slot-definition-initargs slot))
       :initform initform :initform-p presentp))))

(defun prepare-class-description (build name)
  (let ((class (find-class (open-name build name))))
    (unless (%stock-metaclass-p class name)
      (unsupported :metaclass "Class ~S needs a stock standard-class runtime layout." name))
    (closer-mop:finalize-inheritance class)
    (dolist (parent (closer-mop:class-direct-superclasses class))
      (unless (or (source-class-for-metaobject build parent)
                  (eq parent (find-class 'standard-object)))
        (unsupported :external-superclass
                     "Superclass ~S of ~S is outside the owned class source."
                     (class-name parent) name)))
    (let ((precedence (loop for ancestor in (closer-mop:class-precedence-list class)
                            for source = (source-class-for-metaobject build ancestor)
                            when source collect source)))
      (make-class-description
       :name name :type (closed-name build name)
       :allocator (fresh-name build "ALLOCATE-RECORD")
       :constructor (fresh-name build "MAKE-RECORD")
       :predicate (fresh-name build "RECORD-P")
       :metaclass (class-name (class-of class))
       :cpl precedence
       :defaults (loop for (key) in (closer-mop:class-default-initargs class)
                       collect (list key (source-default-initarg build precedence key)))
       :slots (loop for slot in (closer-mop:class-slots class) for index from 0
                    collect (prepare-slot-description build class name precedence slot index))))))

(defun record-float-format (type)
  ;; Retain the declared spelling when this host aliases float formats that
  ;; the receiving compiler distinguishes (notably Mezzano's SHORT-FLOAT).
  (cond ((member type '(short-float single-float double-float long-float)) type)
        ((consp type)
         (case (first type)
           ((short-float single-float double-float long-float) (first type))
           ((or and not complex) (some #'record-float-format (rest type)))
           (otherwise nil)))
        ((and (symbolp type)
              (not (member type '(nil t *)))
              (subtypep type 'float))
         (cond ((subtypep type 'single-float) 'single-float)
               ((subtypep type 'double-float) 'double-float)
               ((subtypep type 'short-float) 'short-float)
               ((subtypep type 'long-float) 'long-float)))))

(defun record-storage-initializer (type)
  "Return an inert unbound initializer and its portable storage type."
  (let ((format (or (record-float-format type) 'single-float)))
    (cond ((or (typep nil type) (subtypep type nil)) (values nil 'null))
          ((subtypep type `(complex ,format))
           (values `(complex (coerce 0 ',format) (coerce 0 ',format))
                   `(complex ,format)))
          ((subtypep type 'float)
           (values `(coerce 0 ',format) format))
          ((subtypep type 'number) (values 0 '(eql 0)))
          (t (values nil 'null)))))

(defun storage-mentions-record-type-p (build type &optional seen)
  (cond ((symbolp type)
         (or (not (null (member type (build-classes build) :test #'eq)))
             (and (source-type-p build type)
                  (not (member type seen :test #'eq))
                  (let ((def (find-if (lambda (form)
                                        (and (eq (first form) 'deftype) (eq (second form) type)))
                                      (build-forms build))))
                    (and def (storage-mentions-record-type-p build (cdddr def) (cons type seen)))))))
        ((consp type)
         (or (storage-mentions-record-type-p build (car type) seen)
             (storage-mentions-record-type-p build (cdr type) seen)))
        (t nil)))

(defun prepare-record-storage (build slot)
  ;; The logical declaration constrains bound values. Physical storage also
  ;; holds an inert value while unbound: numeric zero preserves raw storage,
  ;; whereas a reference slot can use NIL without constructing a dummy object.
  ;; Never evaluate an authored initform to obtain that private placeholder.
  (let* ((type (slot-description-type slot))
         (open-type (rewrite-type build type :open))
         (closed-type (rewrite-type build type :closed)))
    (multiple-value-bind (initform placeholder-type) (record-storage-initializer open-type)
      (setf (slot-description-storage-initform slot) initform
            (slot-description-storage-type slot)
            ;; Closed record classes are always boxed pointers and may mutually
            ;; or self-reference before all DEFSTRUCTs exist. Keeping physical
            ;; slot storage T avoids forward-reference unknown-type blowup in
            ;; DEFSTRUCT while retaining exact write checks and post-DEFSTRUCT
            ;; read THE declarations in RECORD-SLOT-BODY.
            (cond ((storage-mentions-record-type-p build type) t)
                  ((subtypep placeholder-type open-type) closed-type)
                  (t `(or ,closed-type ,placeholder-type)))))))

(defun prepare-records (build)
  (setf (build-layouts build)
        (mapcar (lambda (name) (prepare-class-description build name)) (build-classes build)))
  ;; All class descriptions must exist before translating logical class types
  ;; into unions of the corresponding physical records.
  (dolist (description (build-layouts build))
    (dolist (slot (class-description-slots description))
      (prepare-record-storage build slot))))

(defun closed-exact-class-test (build source-class object-form)
  (let ((description (find-record-class build source-class)))
    (unless description
      (unsupported :record-class "No closed class ~S." source-class))
    `(,(class-description-predicate description) ,object-form)))

(defun closed-class-test (build source-class object-form)
  (let ((object (gensym "RECORD")))
    `(let ((,object ,object-form))
       (or ,@(loop for description in (build-layouts build)
                   when (member source-class (class-description-cpl description))
                     collect `(,(class-description-predicate description) ,object))))))

(defun closed-slot-type-test (build type value)
  (cond ((find-record-class build type) (closed-class-test build type value))
        ((and (consp type) (member (first type) '(and or)))
         (cons (first type) (mapcar (lambda (part) (closed-slot-type-test build part value)) (rest type))))
        ((and (consp type) (eq (first type) 'not) (= (length type) 2))
         `(not ,(closed-slot-type-test build (second type) value)))
        (t `(typep ,value ',(rewrite-type build type :closed)))))

(defun trivial-slot-type-p (type)
  "TYPEP against T never fails, so its check is dead code."
  (eq type t))

(defun record-operation-helper (build operation)
  (let ((reader (closed-name build '%record-read)))
    (ecase operation
      (:read reader) (:write `(setf ,reader))
      (:boundp (closed-name build '%record-boundp))
      (:unbind (closed-name build '%record-unbind)))))

(defun record-slot-function (build operation slot)
  (if (eq operation :write)
      `(setf ,(record-slot-function build :read slot))
      (let ((key (list operation slot)))
        (or (gethash key (build-slot-functions build))
            (setf (gethash key (build-slot-functions build))
                  (fresh-name build (format nil "SLOT-~A" operation)))))))

(defun known-record-slot-p (build slot)
  (some (lambda (description)
          (find slot (class-description-slots description) :key #'slot-description-name))
        (build-layouts build)))

(defun record-reader-form (build object-form slot)
  `(,(record-slot-function build :read slot) ,object-form))

(defun record-writer-form (build object-form slot value-form)
  (let ((object (gensym "RECORD")) (value (gensym "VALUE")))
    `(let* ((,object ,object-form) (,value ,value-form))
       (setf (,(record-slot-function build :read slot) ,object) ,value))))

(defun record-bound-read-form (build slot access)
  (let ((type (slot-description-type slot)))
    (cond ((trivial-slot-type-p type) access)
          ;; Empty logical types can never be bound through a checked store.
          ;; Avoid THE NIL, which some compilers reject even on a dead branch.
          ((subtypep (rewrite-type build type :open) nil)
           `(error 'type-error :datum ,access :expected-type ',type))
          (t `(the ,(rewrite-type build type :closed) ,access)))))

(defun slot-always-bound-p (build description slot)
  (let ((usage (build-usage build)))
    (and (slot-description-initform-p slot)
         (not (has-before-init-method-p build description))
         (not (usage-computed-p usage :unbind))
         (not (usage-slot-p usage :unbind (slot-description-name slot))))))

(defun assign-record-bound-bits (build)
  "Assign per-slot bound bits only for potentially-unbound slots, partitioned
into 60-bit fixnum words so always-bound classes omit RECORD-BOUND completely
and classes with >60 potentially-unbound slots never allocate bignums."
  (dolist (description (build-layouts build))
    (let ((words nil)
          (bit-index 0))
      (dolist (slot (class-description-slots description))
        (if (slot-always-bound-p build description slot)
            (setf (slot-description-bound-accessor slot) nil
                  (slot-description-bound-bit slot) nil)
            (let* ((word-idx (floor bit-index +record-bound-word-bits+))
                   (bit (mod bit-index +record-bound-word-bits+)))
              (when (= word-idx (length words))
                (push (cons (fresh-name build "RECORD-BOUND") 0) words))
              (let ((word (first words)))
                (incf (cdr word))
                (setf (slot-description-bound-accessor slot) (car word)
                      (slot-description-bound-bit slot) bit))
              (incf bit-index))))
      (setf (class-description-bound-accessors description) (nreverse words)))))

(defun record-slot-body (build description slot operation object value)
  (declare (ignore description))
  (let* ((bound-acc (slot-description-bound-accessor slot))
         (bound-bit (slot-description-bound-bit slot))
         (bound (when bound-acc `(,bound-acc ,object)))
         (access `(,(slot-description-field slot) ,object)))
    (ecase operation
      (:read (if (null bound-acc)
                 (record-bound-read-form build slot access)
                 `(if (logbitp ,bound-bit ,bound)
                      ,(record-bound-read-form build slot access)
                      (,(closed-name build '%record-unbound)
                       ,object ',(slot-description-name slot)))))
      (:write
       (let ((type (slot-description-type slot)))
         `(progn
            ,@(unless (trivial-slot-type-p type)
                `((unless ,(closed-slot-type-test build type value)
                    (error 'type-error :datum ,value :expected-type ',type))))
            ,(if bound-acc
                 `(setf ,access ,value ,bound (logior ,bound ,(ash 1 bound-bit)))
                 `(setf ,access ,value))
            ,value)))
      (:boundp (if (null bound-acc) t `(logbitp ,bound-bit ,bound)))
      (:unbind
       (if bound-acc
           `(progn (setf ,access ,(slot-description-storage-initform slot)
                         ,bound (logandc2 ,bound ,(ash 1 bound-bit)))
                   ,object)
           `(progn (setf ,access ,(slot-description-storage-initform slot)) ,object))))))

(defun emit-record-slot-errors (build)
  ;; One slow path retains the complete condition/restart behavior. Repeating
  ;; RESTART-CASE in every class/slot branch bloats the host control-flow graph.
  (let ((object (gensym "RECORD")) (slot (gensym "SLOT")) (value (gensym "VALUE")))
    (emit-form build
      `(defun ,(closed-name build '%record-invalid-slot) (,object ,slot)
         (case (type-of ,object)
           ((,@(mapcar #'class-description-type (build-layouts build))) nil)
           (otherwise
            (error 'type-error :datum ,object
                   :expected-type '(or ,@(mapcar #'class-description-type (build-layouts build))))))
         (error 'simple-error
                :format-control "The slot ~S is missing from the object ~S."
                :format-arguments (list ,slot ,object))))
    ;; Every emitted reader can signal this, and its storing restart forwards
    ;; through the runtime symbol dispatchers. Those therefore become required
    ;; as soon as the slow path is, even when no source call names a slot at
    ;; runtime; leaving them out would emit a SETF of an undefined function.
    (when (usage-operation-p (build-usage build) :unbound)
      (usage-mark-symbol-dispatch (build-usage build) :read)
      (usage-mark-symbol-dispatch (build-usage build) :write)
      (emit-form build
        `(defun ,(closed-name build '%record-unbound) (,object ,slot)
           (restart-case (error 'unbound-slot :instance ,object :name ,slot)
             (use-value (,value) ,value)
             (store-value (,value)
               (setf (,(closed-name build '%record-read) ,object ,slot) ,value))))))))

(defun emit-record-slot-dispatch (build operation)
  (let* ((usage (build-usage build))
         (name (record-operation-helper build operation))
         (object (gensym "RECORD")) (slot-name (gensym "SLOT")) (value (gensym "VALUE"))
         ;; Only the slots an admitted call reaches, or every slot when some
         ;; operand is computed, need a helper and a symbol dispatch arm.
         (slots (usage-slot-operations build usage operation))
         (arguments (if (eq operation :write) (list value object) (list object))))
    (dolist (slot slots)
      (let ((cases (loop for description in (build-layouts build)
                         for field = (find slot (class-description-slots description)
                                           :key #'slot-description-name)
                         when field collect
                           (let* ((never-unbound (and (not (usage-computed-p usage :unbind))
                                                      (not (usage-slot-p usage :unbind (slot-description-name field)))))
                                  (raw-type (slot-description-type field))
                                  (declared-type (if (and (not (trivial-slot-type-p raw-type))
                                                          (not (subtypep (rewrite-type build raw-type :open) nil)))
                                                     (rewrite-type build raw-type :closed)
                                                     t)))
                             (make-slot-case
                              :type (class-description-type description)
                              :predicate (class-description-predicate description)
                              :field (slot-description-field field)
                              :value-type (if (and (slot-description-initform-p field) never-unbound)
                                              declared-type
                                              t)
                              :declared-type declared-type
                              :index (or (slot-description-bound-bit field) 0)
                              :bound-accessor (slot-description-bound-accessor field)
                              :never-unbound-p never-unbound
                              :body (record-slot-body build description field operation object value))))))
        (push (make-slot-plan :name (record-slot-function build operation slot)
                    :operation operation :slot slot :arguments arguments
                    :invalid (closed-name build '%record-invalid-slot)
                    :object object :value value :cases cases)
              (build-slot-plans build))
        (emit-form build
          `(defun ,(record-slot-function build operation slot) ,arguments
             ,(if (<= (length cases) 4)
                  `(cond
                     ,@(loop for case in cases
                             collect `((,(slot-case-predicate case) ,object) ,(slot-case-body case)))
                     (t (,(closed-name build '%record-invalid-slot) ,object ',slot)))
                  `(if (typep ,object 'structure-object)
                       (case (type-of ,object)
                         ,@(loop for case in cases
                                 collect `(,(slot-case-type case) ,(slot-case-body case)))
                         (otherwise (,(closed-name build '%record-invalid-slot) ,object ',slot)))
                       (,(closed-name build '%record-invalid-slot) ,object ',slot)))))))
    ;; The runtime-symbol entry point exists only when some admitted operand is
    ;; computed, or when the unbound read's storing restart forwards here.
    (when (usage-symbol-dispatch-p usage operation)
      (emit-form
       build
       `(defun ,name ,(if (eq operation :write) (list value object slot-name) (list object slot-name))
          (unless (symbolp ,slot-name)
            (error 'type-error :datum ,slot-name :expected-type 'symbol))
          (case ,slot-name
            ,@(loop for slot in slots collect
                    `((,slot) (funcall #',(record-slot-function build operation slot) ,@arguments)))
            (otherwise (,(closed-name build '%record-invalid-slot) ,object ,slot-name))))))))

(defun emit-record-init-method (build init-method)
  (multiple-value-bind (qualifiers lambda-list body)
      (method-parts (record-init-method-form init-method))
    (declare (ignore qualifiers))
    (let* ((ordinary (ordinary-method-lambda-list lambda-list))
           (shape (record-init-method-shape init-method))
           (ignored-rest nil)
           (helper-ll
             (cond
               ((lambda-shape-keyp shape)
                (permissive-method-lambda-list ordinary))
               ((lambda-shape-rest shape)
                ordinary)
               (t
                (let ((aux (position '&aux ordinary))
                      (rest-var (gensym "INITARGS")))
                  (setf ignored-rest rest-var)
                  (append (if aux (subseq ordinary 0 aux) ordinary)
                          (list '&rest rest-var)
                          (when aux (nthcdr aux ordinary))))))))
      (multiple-value-bind (prefix executable) (body-parts body)
        (let ((rewritten
                (rewrite-form build
                              `(lambda ,helper-ll
                                 ,@(build-optimize-declarations build)
                                 ,@(when ignored-rest `((declare (ignore ,ignored-rest))))
                                 ,@prefix
                                 ,@executable)
                              :closed)))
          (emit-form build
                     `(defun ,(record-init-method-helper-name init-method) ,@(rest rewritten))))))))

(defun emit-record-constructor (build description &optional init-methods)
  (let* ((args (gensym "INITARGS")) (object (gensym "RECORD"))
         (value (gensym "VALUE")) (presentp (gensym "PRESENT"))
         (lookup (closed-name build '%find-initarg))
         (before-methods (applicable-init-methods init-methods description :before))
         (after-methods (applicable-init-methods init-methods description :after))
         (all-methods (append before-methods after-methods))
         (allow-all-keys-p (some (lambda (m) (lambda-shape-allow (record-init-method-shape m)))
                                 all-methods))
         (valid-initargs
           (remove-duplicates
            (append (list :allow-other-keys)
                    (loop for slot in (class-description-slots description)
                          append (slot-description-initargs slot))
                    (loop for m in all-methods
                          append (lambda-shape-keys (record-init-method-shape m)))))))
    (emit-form
     build
     `(defun ,(class-description-constructor description) (&rest ,args)
        (unless (evenp (length ,args))
          (error ',(closed-name build '%program-error)
                 :format-control "Odd number of initialization arguments."))
        ,@(loop for (key form) in (class-description-defaults description)
                collect
                `(unless (nth-value 1 (,lookup ,args '(,key)))
                   (setf ,args (append ,args (list ',key ,(rewrite-form build form :closed))))))
        ,@(unless allow-all-keys-p
            `((,(closed-name build '%check-initargs)
               ,args ',valid-initargs
               ',(class-description-name description))))
        (let ((,object (,(class-description-allocator description))))
          ,@(loop for m in before-methods
                  collect `(apply #',(record-init-method-helper-name m) ,object ,args))
          ,@(loop for slot in (class-description-slots description)
                  for bound-acc = (slot-description-bound-accessor slot)
                  for bound-bit = (slot-description-bound-bit slot)
                  for field = (slot-description-field slot)
                  for declared = (rewrite-type build (slot-description-type slot) :closed)
                  for logical-type = (slot-description-type slot)
                  for write-value = (lambda (expr)
                                      (let ((v (gensym "SLOT-VAL")))
                                        `(let ((,v ,expr))
                                           ,@(unless (eq declared t)
                                               `((unless (typep ,v ',declared)
                                                   (error 'type-error :datum ,v :expected-type ',logical-type))))
                                           (setf (,field ,object) ,v)
                                           ,@(when bound-acc
                                               `((setf (,bound-acc ,object)
                                                       (logior (,bound-acc ,object) ,(ash 1 bound-bit)))))
                                           ,v)))
                  collect
                  `(multiple-value-bind (,value ,presentp)
                       (,lookup ,args ',(slot-description-initargs slot))
                     (cond (,presentp
                            ,(funcall write-value value))
                           ,@(when (slot-description-initform-p slot)
                               `((,(if (and before-methods bound-acc)
                                       `(not (logbitp ,bound-bit (,bound-acc ,object)))
                                       t)
                                  ,(funcall write-value
                                            (rewrite-form build (slot-description-initform slot) :closed))))))))
          ,@(loop for m in after-methods
                  collect `(apply #',(record-init-method-helper-name m) ,object ,args))
          ,object)))))

(defun emit-record-make-instance-binding (build)
  ;; A literal owned class reaches its constructor directly. Only a computed
  ;; class operand needs the logical class table, and the usage scan then
  ;; retains it along with the descriptor-checked constructor indirection.
  (let ((class (gensym "CLASS")) (initargs (gensym "INITARGS"))
        (descriptor (gensym "CLASS-DESCRIPTOR"))
        (tablep (usage-needs-metadata-p (build-usage build))))
    (emit-form
     build
     `(defun ,(record-make-instance-name build :closed) (,class &rest ,initargs)
        (cond
          ,@(loop for description in (build-layouts build)
                  collect `((eq ,class ',(class-description-name description))
                            (apply #',(class-description-constructor description) ,initargs)))
          ,(if tablep
               `(t (let ((,descriptor (if (symbolp ,class)
                                          (,(metadata-function-name build 'find-class :closed) ,class)
                                          ,class)))
                     (apply (,(closed-name build '%metadata-class-constructor) ,descriptor) ,initargs)))
               `(t (error 'type-error :datum ,class :expected-type 'symbol))))))))

(defun emit-record-struct (build description)
  (emit-form
   build
   `(defstruct (,(class-description-type description)
                 (:constructor ,(class-description-allocator description) ())
                 (:predicate ,(class-description-predicate description))
                 (:copier nil) (:conc-name nil))
      ,@(loop for (acc . width) in (class-description-bound-accessors description)
              collect `(,acc 0 :type (unsigned-byte ,width)))
      ,@(mapcar (lambda (slot)
                  `(,(slot-description-field slot) ,(slot-description-storage-initform slot)
                    :type ,(slot-description-storage-type slot)))
                (class-description-slots description)))))

(defun emit-records (build &key (emit-structs t))
  (unless (build-layouts build) (return-from emit-records nil))
  (when emit-structs
    (dolist (description (build-layouts build))
      (emit-record-struct build description)))
  (emit-form build
             `(defun ,(closed-name build '%find-initarg) (arguments keys)
                (loop for (key value) on arguments by #'cddr
                      when (member key keys :test #'eq) return (values value t)
                      finally (return (values nil nil)))))
  (let ((args (gensym "INITARGS")) (allowed (gensym "ALLOWED"))
        (class (gensym "CLASS")) (key (gensym "KEY")) (invalid (gensym "INVALID")))
    (emit-form
     build
     `(defun ,(closed-name build '%check-initargs) (,args ,allowed ,class)
        (unless (,(closed-name build '%find-initarg) ,args '(:allow-other-keys))
          (let ((,invalid
                  (loop for (,key) on ,args by #'cddr
                        unless (member ,key ,allowed :test #'eq) collect ,key)))
            (when ,invalid
              (error ',(closed-name build '%program-error) :format-control "Invalid initialization arguments ~S for ~S."
                     :format-arguments (list (nreverse ,invalid) ,class))))))))
  (let ((usage (build-usage build)))
    (when (loop for operation in '(:read :write :boundp :unbind)
                thereis (usage-operation-p usage operation))
      (emit-record-slot-errors build)
      (dolist (operation '(:read :write :boundp :unbind))
        (emit-record-slot-dispatch build operation))))
  (let ((init-methods (collect-record-init-methods build)))
    (dolist (m init-methods)
      (emit-record-init-method build m))
    (dolist (description (build-layouts build))
      (emit-record-constructor build description init-methods)))
  ;; Construction is a published plan entry, so its binding always exists.
  ;; Only its computed-class arm depends on the logical class table.
  (emit-record-make-instance-binding build))

(defun emit-record-typep (build)
  "Emit closed runtime TYPEP support for non-literal type specifiers."
  (unless (has-owned-types-p build) (return-from emit-record-typep nil))
  (let* ((object (gensym "OBJECT")) (type (gensym "TYPE")) (env (gensym "ENV"))
         (part (gensym "PART")) (head (gensym "HEAD")) (mapped (gensym "MAPPED"))
         (resolver (closed-name build '%resolve-closed-type))
         (slow (closed-name build '%record-typep-slow))
         (fast (closed-name build '%record-typep))
         (metadatap (usage-needs-metadata-p (build-usage build)))
         (physical-types '(structure-object standard-object generic-function compiled-function
                           class standard-class)))
    (emit-form
     build
     `(defun ,resolver (,type)
        (labels ((,resolver (,type)
                   (cond
                     ((symbolp ,type)
                      (when (member ,type ',physical-types)
                        (error 'simple-error
                               :format-control "Physical type ~S needs a logical representation check."
                               :format-arguments (list ,type)))
                      (case ,type
                        ,@(loop for description in (build-layouts build)
                                for name = (class-description-name description)
                                collect `((,name) ',(rewrite-type build name :closed)))
                        ,@(loop for condition in (build-conditions build)
                                collect `((,condition) ',(closed-name build condition)))
                        ,@(loop for type-name in (build-types build)
                                collect `((,type-name) ',(closed-name build type-name)))
                        (otherwise ,type)))
                     ((consp ,type)
                      (let ((,head (first ,type)))
                        (cond
                          ((member ,head '(member eql integer rational real float short-float
                                           single-float double-float long-float signed-byte
                                           unsigned-byte mod satisfies))
                           ,type)
                          ((member ,head '(array simple-array vector))
                           (if (rest ,type)
                               (list* ,head
                                      (if (eq (second ,type) '*) '* (,resolver (second ,type)))
                                      (cddr ,type))
                               ,type))
                          (t
                           (let ((,mapped (if (symbolp ,head)
                                              (case ,head
                                                ,@(loop for type-name in (build-types build)
                                                        collect `((,type-name) ',(closed-name build type-name)))
                                                (otherwise ,head))
                                              ,head)))
                             (cons ,mapped
                                   (mapcar (lambda (,part)
                                             (if (or (eq ,part '*) (numberp ,part) (keywordp ,part))
                                                 ,part (,resolver ,part)))
                                           (rest ,type))))))))
                     (t ,type))))
          (,resolver ,type))))
    (emit-form
     build
     `(defun ,slow (,object ,type &optional ,env)
        (cond
          ,@(when metadatap
              `(((,(closed-name build '%logical-class-p) ,type)
                 (if (,(closed-name build '%logical-class-owned-p) ,type)
                     (,fast ,object (,(closed-name build '%logical-class-name) ,type) ,env)
                     (error 'simple-error
                            :format-control "Physical type ~S needs a logical representation check."
                            :format-arguments (list (,(closed-name build '%logical-class-name) ,type)))))))
          ((symbolp ,type)
           (when (member ,type ',physical-types)
             (error 'simple-error
                    :format-control "Physical type ~S needs a logical representation check."
                    :format-arguments (list ,type)))
           (if ,env (typep ,object ,type ,env) (typep ,object ,type)))
          ((consp ,type)
           (case (first ,type)
             ((and)
              (loop for ,part in (rest ,type) always (,fast ,object ,part ,env)))
             ((or)
              (loop for ,part in (rest ,type) thereis (,fast ,object ,part ,env)))
             ((not)
              (if (and (consp (rest ,type)) (null (cddr ,type)))
                  (not (,fast ,object (second ,type) ,env))
                  (if ,env (typep ,object ,type ,env) (typep ,object ,type))))
             ((member eql integer rational real float short-float single-float
               double-float long-float signed-byte unsigned-byte mod)
              (if ,env (typep ,object ,type ,env) (typep ,object ,type)))
             (otherwise
              (let ((,mapped (,resolver ,type)))
                (if ,env (typep ,object ,mapped ,env) (typep ,object ,mapped))))))
          (t (if ,env (typep ,object ,type ,env) (typep ,object ,type))))))
    (emit-form
     build
     `(defun ,fast (,object ,type &optional ,env)
        (if ,env
            (,slow ,object ,type ,env)
            (case ,type
              ,@(loop for description in (build-layouts build)
                      for name = (class-description-name description)
                      collect `((,name)
                                (or ,@(loop for sub in (build-layouts build)
                                            when (member name (class-description-cpl sub))
                                              collect `(,(class-description-predicate sub) ,object)))))
              ,@(loop for struct-name in (build-structs build)
                      when (source-struct-class-p build struct-name)
                        collect `((,struct-name) (typep ,object ',(closed-name build struct-name))))
              ,@(loop for condition in (build-conditions build)
                      collect `((,condition) (typep ,object ',(closed-name build condition))))
              ,@(loop for type-name in (build-types build)
                      when (deftype-accepts-zero-args-p build type-name)
                        collect `((,type-name) (typep ,object ',(closed-name build type-name))))
              (otherwise (,slow ,object ,type nil))))))))

(defun record-type-mentioned-p (build type)
  (if (consp type)
      (some (lambda (part) (record-type-mentioned-p build part)) type)
      (member type (build-classes build))))

(defun record-operation-form (build form phase)
  "Return a replacement and true when this is an owned record operation.
Operands remain source forms for the shared lexical rewriter."
  (let ((operator (first form)))
    (case operator
      (make-instance
       (require-owned-class-universe build)
       ;; Direct and captured calls share the same replacement function.
       ;; Ordinary evaluation completes every operand before class lookup.
       (values `(,(record-make-instance-name build phase) ,@(rest form)) t))
      ((slot-value slot-boundp slot-makunbound)
       (if (eq phase :open) (values form t)
           (let* ((operation (ecase operator (slot-value :read) (slot-boundp :boundp)
                                                   (slot-makunbound :unbind)))
                  (slot (third form)))
             (values (if (and (quoted slot) (symbolp (second slot))
                              (known-record-slot-p build (second slot)))
                         `(,(record-slot-function build operation (second slot)) ,(second form))
                         `(,(record-operation-helper build operation) ,@(rest form))) t))))
      (typep
       (let ((type-form (third form)))
         (cond
           ((and (consp type-form) (eq (first type-form) 'quote)
                 (null (cddr type-form)) (record-type-mentioned-p build (second type-form)))
            (let ((type (second type-form)) (value (gensym "TYPE-VALUE")))
              (unless (record-slot-type-supported-p build type)
                (unsupported :record-type "Unsupported closed class type ~S." type))
              (values (if (eq phase :open)
                          `(typep ,(second form) ',(rewrite-type build type :open) ,@(cdddr form))
                          `(let ((,value ,(second form)))
                             ,@(cdddr form)
                             ,(closed-slot-type-test build type value)))
                      t)))
           ((and (consp (cddr form))
                 (not (quoted type-form))
                 (not (member type-form '(t nil)))
                 (has-owned-types-p build))
            (values `(,(mapped-name build '%record-typep phase) ,@(rest form)) t))))))))
