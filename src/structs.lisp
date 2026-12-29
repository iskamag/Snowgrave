(in-package #:snowgrave)

;;; Owned DEFSTRUCT parsing, indexing, normalization, and open/closed lowering.

(defstruct struct-description
  name docstring direct-slots conc-prefix
  constructors predicate copier
  include-parent include-slots
  type named initial-offset
  print-function print-object extra-options
  effective-slots accessors writable-accessors)

(defun source-struct-class-p (build name)
  (let ((desc (and (symbolp name) (gethash name (build-struct-table build)))))
    (and desc (null (struct-description-type desc)))))

(defun struct-slot-name (slot)
  (if (consp slot) (first slot) slot))

(defun struct-slot-read-only-p (slot)
  (and (consp slot) (cddr slot) (not (null (getf (cddr slot) :read-only)))))

(defun validate-struct-slot (slot struct-name)
  (cond ((and (symbolp slot) slot (not (keywordp slot))) slot)
        ((and (consp slot) (symbolp (first slot)) (first slot) (not (keywordp (first slot)))
              (or (null (rest slot))
                  (and (consp (rest slot))
                       (evenp (length (cddr slot)))
                       (loop for (key) on (cddr slot) by #'cddr
                             always (member key '(:type :read-only))))))
         slot)
        (t (unsupported :definition "Invalid DEFSTRUCT slot ~S in ~S." slot struct-name))))

(defun parse-struct-definition (form)
  (unless (and (consp form) (eq (first form) 'defstruct) (consp (rest form)))
    (unsupported :definition "Invalid DEFSTRUCT ~S." form))
  (let* ((head (second form))
         (name (if (consp head) (first head) head))
         (raw-options (if (consp head) (rest head) nil))
         (body (cddr form))
         (docstring nil))
    (unless (and (symbolp name) name (not (keywordp name)))
      (unsupported :definition "Invalid DEFSTRUCT name ~S." name))
    (when (and (stringp (first body)) (or (rest body) (null (rest body))))
      ;; A leading string in DEFSTRUCT is always documentation (slot names are symbols).
      (setf docstring (pop body)))
    (let* ((pkg (or (symbol-package name) *package*))
           (conc-prefix (concatenate 'string (symbol-name name) "-"))
           (ctor-seen nil)
           (constructors nil)
           (predicate :default)
           (copier :default)
           (include-parent nil)
           (include-slots nil)
           (struct-type nil)
           (named nil)
           (initial-offset nil)
           (print-function nil)
           (print-object nil)
           (extra-options nil))
      (dolist (opt raw-options)
        (let* ((listp (consp opt))
               (key (if listp (first opt) opt))
               (args (if listp (rest opt) nil)))
          (case key
            (:conc-name
             (cond ((or (null args) (null (first args))) (setf conc-prefix ""))
                   ((and (null (rest args)) (or (stringp (first args)) (symbolp (first args))))
                    (setf conc-prefix (string (first args))))
                   (t (unsupported :definition "Invalid :CONC-NAME option ~S in ~S." opt name))))
            (:constructor
             (setf ctor-seen t)
             (cond ((null args)
                    (push (list (intern (format nil "MAKE-~A" (symbol-name name)) pkg)) constructors))
                   ((and (null (rest args)) (null (first args)))
                    ;; (:constructor nil) suppresses default constructor.
                    nil)
                   ((and (null (rest args)) (symbolp (first args)))
                    (push (list (first args)) constructors))
                   ((and (= (length args) 2) (symbolp (first args)) (listp (second args)))
                    (push (list (first args) (second args)) constructors))
                   (t (unsupported :definition "Invalid :CONSTRUCTOR option ~S in ~S." opt name))))
            (:predicate
             (cond ((null args) (setf predicate :default))
                   ((and (null (rest args)) (null (first args))) (setf predicate nil))
                   ((and (null (rest args)) (symbolp (first args))) (setf predicate (first args)))
                   (t (unsupported :definition "Invalid :PREDICATE option ~S in ~S." opt name))))
            (:copier
             (cond ((null args) (setf copier :default))
                   ((and (null (rest args)) (null (first args))) (setf copier nil))
                   ((and (null (rest args)) (symbolp (first args))) (setf copier (first args)))
                   (t (unsupported :definition "Invalid :COPIER option ~S in ~S." opt name))))
            (:include
             (unless (and args (symbolp (first args)))
               (unsupported :definition "Invalid :INCLUDE option ~S in ~S." opt name))
             (when include-parent
               (unsupported :definition "Multiple :INCLUDE options in ~S." name))
             (setf include-parent (first args)
                   include-slots (rest args))
             (dolist (s include-slots) (validate-struct-slot s name)))
            (:type
             (unless (and args (null (rest args)))
               (unsupported :definition "Invalid :TYPE option ~S in ~S." opt name))
             (setf struct-type (first args)))
            (:named
             (setf named t))
            (:initial-offset
             (unless (and args (null (rest args)) (integerp (first args)) (>= (first args) 0))
               (unsupported :definition "Invalid :INITIAL-OFFSET option ~S in ~S." opt name))
             (setf initial-offset (first args)))
            (:print-function
             (setf print-function (if args (first args) :default)))
            (:print-object
             (setf print-object (if args (first args) :default)))
            ((:area :sealed)
             (push opt extra-options))
            (otherwise
             (unsupported :definition "Unsupported DEFSTRUCT option ~S in ~S." opt name)))))
      (dolist (s body) (validate-struct-slot s name))
      (unless ctor-seen
        (setf constructors (list (list (intern (format nil "MAKE-~A" (symbol-name name)) pkg)))))
      (when (eq predicate :default)
        (setf predicate (if (and struct-type (not named))
                            nil
                            (intern (format nil "~A-P" (symbol-name name)) pkg))))
      (when (eq copier :default)
        (setf copier (intern (format nil "COPY-~A" (symbol-name name)) pkg)))
      (make-struct-description
       :name name :docstring docstring :direct-slots body
       :conc-prefix conc-prefix
       :constructors (nreverse constructors)
       :predicate predicate :copier copier
       :include-parent include-parent :include-slots include-slots
       :type struct-type :named named :initial-offset initial-offset
       :print-function print-function :print-object print-object
       :extra-options (nreverse extra-options)))))

(defun register-source-struct (build form)
  (let* ((desc (parse-struct-definition form))
         (name (struct-description-name desc))
         (pkg (or (symbol-package name) *package*))
         (parent-name (struct-description-include-parent desc))
         (effective nil))
    (when (gethash name (build-struct-table build))
      (unsupported :redefinition "Repeated DEFSTRUCT definition ~S requires a new unit." name))
    (when parent-name
      (let ((parent-desc (gethash parent-name (build-struct-table build))))
        (unless parent-desc
          (unsupported :external-superclass
                       "Included structure ~S of ~S is outside the owned source."
                       parent-name name))
        (dolist (pair (struct-description-effective-slots parent-desc))
          (let* ((sname (car pair))
                 (override (find sname (struct-description-include-slots desc)
                                 :key #'struct-slot-name :test #'string=))
                 (ro (if override (or (cdr pair) (struct-slot-read-only-p override)) (cdr pair))))
            (push (cons sname ro) effective)))))
    (dolist (slot (struct-description-direct-slots desc))
      (push (cons (struct-slot-name slot) (struct-slot-read-only-p slot)) effective))
    (setf effective (nreverse effective)
          (struct-description-effective-slots desc) effective)
    (let ((conc (struct-description-conc-prefix desc))
          (accessors nil)
          (writable nil))
      (dolist (pair effective)
        (let ((acc (intern (concatenate 'string conc (symbol-name (car pair))) pkg)))
          (push acc accessors)
          (unless (cdr pair) (push (list 'setf acc) writable))))
      (setf (struct-description-accessors desc) (nreverse accessors)
            (struct-description-writable-accessors desc) (nreverse writable)))
    ;; Validate no CL standard symbol collisions.
    (dolist (sym (append (list name)
                         (mapcar #'first (struct-description-constructors desc))
                         (when (struct-description-predicate desc)
                           (list (struct-description-predicate desc)))
                         (when (struct-description-copier desc)
                           (list (struct-description-copier desc)))
                         (struct-description-accessors desc)))
      (when (and (symbolp sym) (eq (symbol-package sym) (find-package :cl)))
        (unsupported :standard-definition "Cannot replace standard definition ~S." sym)))
    (setf (gethash name (build-struct-table build)) desc)
    (push name (build-structs build))
    ;; Map struct type, constructors, predicate, copier, and exact :conc-name accessors
    ;; in BOTH :open and :closed namespaces.
    (dolist (phase '(:open :closed))
      (let* ((mapped-struct (mapped-name build name phase))
             (mapped-prefix (concatenate 'string (symbol-name mapped-struct) "-"))
             (target-pkg (if (eq phase :open) (build-open-package build) (build-output-package build)))
             (acc-table (if (eq phase :open)
                            (build-open-struct-accessors build)
                            (build-closed-struct-accessors build))))
        (dolist (ctor (struct-description-constructors desc))
          (mapped-name build (first ctor) phase))
        (when (struct-description-predicate desc)
          (mapped-name build (struct-description-predicate desc) phase))
        (when (struct-description-copier desc)
          (mapped-name build (struct-description-copier desc) phase))
        (loop for pair in effective
              for src-acc in (struct-description-accessors desc)
              for dst-acc = (intern (concatenate 'string mapped-prefix (symbol-name (car pair))) target-pkg)
              do (unless (gethash src-acc acc-table)
                   (setf (gethash src-acc acc-table) dst-acc)))))
    (dolist (ctor (struct-description-constructors desc))
      (push (first ctor) (build-struct-constructors build))
      (setf (gethash (first ctor) (build-function-set build)) t))
    (when (struct-description-predicate desc)
      (push (struct-description-predicate desc) (build-struct-predicates build))
      (setf (gethash (struct-description-predicate desc) (build-function-set build)) t))
    (when (struct-description-copier desc)
      (push (struct-description-copier desc) (build-struct-copiers build))
      (setf (gethash (struct-description-copier desc) (build-function-set build)) t))
    (dolist (acc (struct-description-accessors desc))
      (pushnew acc (build-struct-accessors build) :test #'eq)
      (setf (gethash acc (build-struct-accessor-set build)) t
            (gethash acc (build-function-set build)) t))
    (dolist (wacc (struct-description-writable-accessors desc))
      (setf (gethash wacc (build-function-set build)) t))
    desc))

(defun normalize-struct-slot (slot environment)
  (if (and (consp slot) (rest slot))
      (list* (first slot) (normalize-source-expression (second slot) environment) (cddr slot))
      slot))

(defun normalize-struct-boa (boa-ll environment)
  (if (or (null boa-ll) (every #'symbolp boa-ll))
      boa-ll
      (second (normalize-source-expression `(lambda ,boa-ll nil) environment))))

(defun normalize-struct-definition (form environment)
  (let* ((desc (parse-struct-definition form))
         (head (second form))
         (name (struct-description-name desc))
         (raw-options (if (consp head) (rest head) nil))
         (normalized-options
           (mapcar (lambda (opt)
                     (cond ((and (consp opt) (eq (first opt) :constructor) (= (length opt) 3))
                            (list :constructor (second opt)
                                  (normalize-struct-boa (third opt) environment)))
                           ((and (consp opt) (eq (first opt) :include))
                            (list* :include (second opt)
                                   (mapcar (lambda (s) (normalize-struct-slot s environment))
                                           (cddr opt))))
                           (t opt)))
                   raw-options))
         (normalized-slots
           (mapcar (lambda (s) (normalize-struct-slot s environment))
                   (struct-description-direct-slots desc))))
    `(defstruct ,(if (consp head) (cons name normalized-options) name)
       ,@(when (struct-description-docstring desc) (list (struct-description-docstring desc)))
       ,@normalized-slots)))

(defun rewrite-struct-slot (build slot phase)
  (cond ((symbolp slot) slot)
        ((null (rest slot)) slot)
        (t (list* (first slot)
                  (rewrite-form build (second slot) phase)
                  (loop for (key val) on (cddr slot) by #'cddr
                        append (list key (if (eq key :type)
                                             (rewrite-type build val phase)
                                             val)))))))

(defun rewrite-struct-boa (build boa-ll phase)
  (if (or (null boa-ll) (every #'symbolp boa-ll))
      boa-ll
      (second (rewrite-form build `(lambda ,boa-ll nil) phase))))

(defun rewrite-struct-definition (build form phase)
  (let* ((desc (parse-struct-definition form))
         (name (struct-description-name desc))
         (mapped-struct (mapped-name build name phase))
         (mapped-prefix (concatenate 'string (symbol-name mapped-struct) "-"))
         (ctors (struct-description-constructors desc))
         (ctor-options
           (if (null ctors)
               '((:constructor nil))
               (mapcar (lambda (ctor)
                         (if (rest ctor)
                             (list :constructor (mapped-name build (first ctor) phase)
                                   (rewrite-struct-boa build (second ctor) phase))
                             (list :constructor (mapped-name build (first ctor) phase))))
                       ctors)))
         (pred (struct-description-predicate desc))
         (copier (struct-description-copier desc))
         (inc (struct-description-include-parent desc))
         (pf (struct-description-print-function desc))
         (po (struct-description-print-object desc)))
    `(defstruct (,mapped-struct
                 (:conc-name ,mapped-prefix)
                 ,@ctor-options
                 ,(if pred `(:predicate ,(mapped-name build pred phase)) '(:predicate nil))
                 ,(if copier `(:copier ,(mapped-name build copier phase)) '(:copier nil))
                 ,@(when inc
                     (list `(:include ,(mapped-name build inc phase)
                              ,@(mapcar (lambda (s) (rewrite-struct-slot build s phase))
                                        (struct-description-include-slots desc)))))
                 ,@(when (struct-description-type desc)
                     (list `(:type ,(struct-description-type desc))))
                 ,@(when (struct-description-named desc) (list :named))
                 ,@(when (struct-description-initial-offset desc)
                     (list `(:initial-offset ,(struct-description-initial-offset desc))))
                 ,@(when pf
                     (list (if (eq pf :default)
                               '(:print-function)
                               `(:print-function ,(resolve-ordinary-function build pf phase nil)))))
                 ,@(when po
                     (list (if (eq po :default)
                               '(:print-object)
                               `(:print-object ,(resolve-ordinary-function build po phase nil)))))
                 ,@(struct-description-extra-options desc))
       ,@(when (struct-description-docstring desc) (list (struct-description-docstring desc)))
       ,@(mapcar (lambda (s) (rewrite-struct-slot build s phase))
                 (struct-description-direct-slots desc)))))

(defun scan-struct-usage (build usage form)
  (let ((desc (parse-struct-definition form)))
    (dolist (ctor (struct-description-constructors desc))
      (when (and (rest ctor) (not (every #'symbolp (second ctor))))
        (scan-usage-form build usage `(lambda ,(second ctor) nil))))
    (dolist (slot (append (struct-description-include-slots desc)
                          (struct-description-direct-slots desc)))
      (when (and (consp slot) (rest slot))
        (scan-usage-form build usage (second slot))))))

(defun struct-includes-p (build child ancestor)
  (let ((cur child))
    (loop while cur do
      (when (eq cur ancestor) (return t))
      (let ((desc (gethash cur (build-struct-table build))))
        (setf cur (and desc (struct-description-include-parent desc)))))))

(defun struct-descendants (build name)
  (loop for candidate in (build-structs build)
        when (and (not (eq candidate name))
                  (source-struct-class-p build candidate)
                  (struct-includes-p build candidate name))
        collect candidate))
