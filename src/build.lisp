(in-package #:snowgrave)

;;; Disposable state for the open and closed compilation namespaces.
(defstruct build
  identity declaration forms open-package output-package
  classes conditions condition-accessors types
  functions generics globals constants method-sources layouts
  (generic-plans nil) (slot-plans nil) (accessor-functions nil)
  (generated nil) (sequence 0)
  (open-names (make-hash-table :test #'equal))
  (closed-names (make-hash-table :test #'equal))
  (open-literals (make-array 0 :adjustable t :fill-pointer 0))
  (closed-literals (make-array 0 :adjustable t :fill-pointer 0))
  (open-literal-index (make-hash-table :test #'eq))
  (closed-literal-index (make-hash-table :test #'eq))
  (slot-functions (make-hash-table :test #'equal))
  open-literal-name closed-literal-name usage)

(defun mapped-name (build name phase)
  (if (consp name)
      (list 'setf (mapped-name build (second name) phase))
      (let ((table (if (eq phase :open) (build-open-names build) (build-closed-names build)))
            (package (if (eq phase :open) (build-open-package build) (build-output-package build))))
        (or (gethash name table)
            (setf (gethash name table)
                  (loop for index from (hash-table-count table)
                        for candidate = (format nil "~A-~D" (symbol-name name) index)
                        unless (find-symbol candidate package)
                          return (intern candidate package)))))))
(defun open-name (build name) (mapped-name build name :open))
(defun closed-name (build name) (mapped-name build name :closed))
(defun fresh-name (build prefix)
  (let ((package (build-output-package build)))
    (loop for candidate = (format nil "%~A-~D" prefix (incf (build-sequence build)))
          unless (find-symbol candidate package) return (intern candidate package))))
(defun emit-form (build form) (push form (build-generated build)) form)

(defun function-name-p (name)
  (or (symbolp name) (and (consp name) (eq (first name) 'setf)
                         (consp (rest name)) (null (cddr name)) (symbolp (second name)))))
(defun source-function-p (build name)
  (or (member name (build-functions build) :test #'equal)
      (member name (build-generics build) :test #'equal)
      (member name (build-condition-accessors build) :test #'equal)))
(defun source-class-p (build name) (member name (build-classes build)))
(defun source-condition-p (build name) (member name (build-conditions build)))
(defun source-type-p (build name) (member name (build-types build)))
(defun find-source-definition (build operator name)
  (find-if (lambda (form) (and (eq (first form) operator) (equal (second form) name)))
           (build-forms build)))
(defun generic-block-name (name)
  "The block name DEFUN/DEFMETHOD establishes for its body."
  (if (consp name) (second name) name))

(defun source-block-form (name body)
  `(block ,(generic-block-name name) ,@body))

(defun quoted (form)
  (and (consp form) (eq (first form) 'quote) (consp (rest form)) (null (cddr form))))
