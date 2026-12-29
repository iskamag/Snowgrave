(in-package #:snowgrave)

(defun strip-expanded-macrolets (form)
  "Drop already-expanded MACROLET and SYMBOL-MACROLET headers in expression positions,
preserving declarations via LOCALLY without touching binding/declaration syntax."
  (labels ((strip-body (forms)
             (multiple-value-bind (prefix executable) (body-parts forms)
               (append prefix (mapcar #'strip executable))))
           (strip-lambda-list (ll)
             (let ((mode :required))
               (mapcar (lambda (item)
                         (cond ((member item lambda-list-keywords) (setf mode item) item)
                               ((and (member mode '(&optional &key &aux))
                                     (consp item) (consp (rest item)))
                                (list* (first item) (strip (second item)) (cddr item)))
                               (t item)))
                       ll)))
           (strip (node)
             (when (atom node) (return-from strip node))
             (case (first node)
               ((quote go declare load-time-value) node)
               ((macrolet symbol-macrolet)
                `(locally ,@(strip-body (cddr node))))
               (function
                (if (and (consp (second node)) (eq (first (second node)) 'lambda))
                    `(function (lambda ,(strip-lambda-list (second (second node)))
                                 ,@(strip-body (cddr (second node)))))
                    node))
               (lambda
                `(lambda ,(strip-lambda-list (second node)) ,@(strip-body (cddr node))))
               ((let let*)
                `(,(first node)
                  ,(mapcar (lambda (b)
                             (if (consp b)
                                 (if (consp (rest b)) (list (first b) (strip (second b))) b)
                                 b))
                           (second node))
                  ,@(strip-body (cddr node))))
               ((flet labels)
                `(,(first node)
                  ,(mapcar (lambda (fn)
                             `(,(first fn) ,(strip-lambda-list (second fn))
                               ,@(strip-body (cddr fn))))
                           (second node))
                  ,@(strip-body (cddr node))))
               (locally
                `(locally ,@(strip-body (rest node))))
               (block
                `(block ,(second node) ,@(mapcar #'strip (cddr node))))
               (return-from
                `(return-from ,(second node) ,@(mapcar #'strip (cddr node))))
               (tagbody
                `(tagbody ,@(mapcar (lambda (item) (if (atom item) item (strip item))) (rest node))))
               (the
                `(the ,(second node) ,(strip (third node))))
               (setq
                `(setq ,@(loop for (var val) on (rest node) by #'cddr
                               append (list var (strip val)))))
               (setf
                `(setf ,@(loop for (place val) on (rest node) by #'cddr
                               append (list (if (consp place)
                                                (cons (first place) (mapcar #'strip (rest place)))
                                                place)
                                            (strip val)))))
               ((dotimes %dotimes)
                (let* ((taggedp (eq (first node) '%dotimes))
                       (bname (when taggedp (second node)))
                       (spec (if taggedp (third node) (second node)))
                       (body (if taggedp (cdddr node) (cddr node))))
                  (destructuring-bind (var count &optional (res nil res-p)) spec
                    (multiple-value-bind (prefix exec) (body-parts body)
                      (let ((new-spec `(,var ,(strip count) ,@(when res-p (list (strip res)))))
                            (new-exec (mapcar (lambda (item) (if (atom item) item (strip item))) exec)))
                        (if taggedp
                            `(%dotimes ,bname ,new-spec ,@prefix ,@new-exec)
                            `(dotimes ,new-spec ,@prefix ,@new-exec)))))))
               (multiple-value-bind
                `(multiple-value-bind ,(second node) ,(strip (third node))
                   ,@(strip-body (cdddr node))))
               ((handler-bind restart-bind)
                `(,(first node)
                  ,(loop for (name val . opts) in (second node)
                         collect `(,name ,(strip val)
                                         ,@(loop for (k v) on opts by #'cddr append (list k (strip v)))))
                  ,@(strip-body (cddr node))))
               (handler-case
                `(handler-case ,(strip (second node))
                   ,@(loop for (type ll . forms) in (cddr node)
                           collect `(,type ,(strip-lambda-list ll) ,@(strip-body forms)))))
               (restart-case
                `(restart-case ,(strip (second node))
                   ,@(loop for (name ll . forms) in (cddr node)
                           collect (let ((opts nil))
                                     (loop while (keywordp (first forms))
                                           do (push (pop forms) opts) (push (strip (pop forms)) opts))
                                     `(,name ,(strip-lambda-list ll) ,@(nreverse opts) ,@(strip-body forms))))))
               (check-type
                `(check-type ,(if (symbolp (second node)) (second node) (strip (second node)))
                             ,(third node) ,@(cdddr node)))
               (assert
                `(assert ,(strip (second node))
                         ,(mapcar #'strip (third node))
                         ,@(mapcar #'strip (cdddr node))))
               (otherwise
                (cons (if (consp (first node)) (strip (first node)) (first node))
                      (mapcar #'strip (rest node)))))))
    (strip form)))

;; Snapshot host macroexpansion before either namespace is constructed.
;; Both compilations then consume the same expanded source and literal graph.
(defun normalize-source-expression (form environment)
  (strip-expanded-macrolets
   (walk-source-form
    form environment
    (lambda (node context lexical)
      (declare (ignore lexical))
      (if (and (eq context :eval) (consp node) (eq (first node) 'quote))
          ;; Literal identity is independent of the shape of its source use.
          (values node t)
          node)))))

(defun normalize-source-lambda (name lambda-list body environment)
  (multiple-value-bind (prefix executable) (body-parts body)
    (normalize-source-expression
     `(lambda ,lambda-list ,@prefix ,(source-block-form name executable))
     environment)))

(defun normalize-source-class (form environment)
  (map-class-definition
   form #'identity
   (lambda (key value)
     (if (eq key :initform) (normalize-source-expression value environment) value))))

(defun normalize-source-method (form environment)
  (multiple-value-bind (qualifiers lambda-list body) (method-parts form)
    (let* ((name (second form))
           (ordinary (ordinary-method-lambda-list lambda-list))
           (required (position-if (lambda (item) (member item lambda-list-keywords)) lambda-list))
           (count (or required (length lambda-list)))
           (normalized (normalize-source-lambda name ordinary body environment)))
      ;; The lexical walker sees ordinary variable bindings. Restore only the
      ;; required specializers; optional/key initforms come from its snapshot.
      `(defmethod ,name ,@qualifiers
           ,(append (subseq lambda-list 0 count) (nthcdr count (second normalized)))
         ,@(cddr normalized)))))

(defun normalize-source-condition (form environment)
  (destructuring-bind (operator name parents slots &rest options) form
    `(,operator ,name ,parents
       ,(mapcar (lambda (slot)
                  (if (symbolp slot) slot
                      (cons (first slot)
                            (loop for (key value) on (rest slot) by #'cddr
                                  append (list key
                                               (if (eq key :initform)
                                                   (normalize-source-expression value environment)
                                                   value))))))
                slots)
       ,@(mapcar (lambda (option)
                   (case (first option)
                     (:default-initargs
                      (cons :default-initargs
                            (loop for (key value) on (rest option) by #'cddr
                                  append (list key (normalize-source-expression value environment)))))
                     (:report
                      (let ((spec (second option)))
                        (if (and (consp spec) (eq (first spec) 'lambda))
                            (list :report (normalize-source-expression spec environment))
                            option)))
                     (otherwise option)))
                 options))))

(defun normalize-source-type (form environment)
  (destructuring-bind (operator name lambda-list &rest body) form
    (let ((normalized (normalize-source-expression `(lambda ,lambda-list ,@body) environment)))
      `(,operator ,name ,(second normalized) ,@(cddr normalized)))))

(defun normalize-owned-source (build)
  "Freeze owned bodies and initializers once, preserving names and literals."
  (let ((*unit-macro-expanders* (build-macro-expanders build))
        (*source-struct-accessors* (build-struct-accessor-set build))
        (environment
          (cl-environments:augment-environment
           nil :function (remove-duplicates (append (build-functions build)
                                                    (build-generics build)
                                                    (build-condition-accessors build)
                                                    (build-struct-constructors build)
                                                    (build-struct-predicates build)
                                                    (build-struct-copiers build)
                                                    (build-struct-accessors build))
                                            :test #'equal))))
    (setf (build-forms build)
          (mapcar
           (lambda (form)
             (case (first form)
               (defun
                (let ((normalized (normalize-source-lambda (second form) (third form)
                                                          (cdddr form) environment)))
                  (list* 'defun (second form) (rest normalized))))
               (defmethod (normalize-source-method form environment))
               (defclass (normalize-source-class form environment))
               (defstruct (normalize-struct-definition form environment))
               (define-condition (normalize-source-condition form environment))
               (deftype form)
               ((defvar defparameter defconstant)
                (if (cddr form)
                    (list* (first form) (second form)
                           (normalize-source-expression (third form) environment)
                           (cdddr form))
                    form))
               (otherwise form)))
           (build-forms build)))
    (setf (build-method-sources build)
          (remove-if-not (lambda (form) (eq (first form) 'defmethod)) (build-forms build))))
  build)
