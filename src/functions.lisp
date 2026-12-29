(in-package #:snowgrave)

(defun entry-domain-test (build domain variable)
  (cond ((source-class-p build domain) (closed-class-test build domain variable))
        ((and (consp domain) (eq (first domain) 'eql))
         (unless (or (numberp (second domain)) (characterp (second domain)) (symbolp (second domain)))
           (unsupported :configuration-input "Object identity capture is outside the source core."))
         `(eql ,variable ',(second domain)))
        (t `(typep ,variable ',domain))))

(defun emit-declaims (build)
  (dolist (form (build-forms build))
    (when (eq (first form) 'declaim)
      (dolist (spec (rest form))
        (case (first spec)
          (inline
           (dolist (name (rest spec))
             (cond ((member name (build-generics build) :test #'equal)
                    (pushnew name (build-inline-generics build) :test #'equal))
                   ((member name (build-functions build) :test #'equal)
                    (pushnew (closed-name build name) (build-inline-functions build) :test #'equal)))))
          (notinline
           (dolist (name (rest spec))
             (setf (build-inline-generics build)
                   (remove name (build-inline-generics build) :test #'equal)
                   (build-inline-functions build)
                   (remove (closed-name build name) (build-inline-functions build) :test #'equal))))))
      (let ((rewritten (rewrite-declaim-definition build form :closed)))
        (when rewritten (emit-form build rewritten))))))

(defun entry-required-parameters (name lambda-list)
  "Extract required entry parameter symbols and whether &OPTIONAL/&KEY/&AUX appear."
  (let ((required nil) (variable-arity-p nil))
    (dolist (item lambda-list (values (nreverse required) variable-arity-p))
      (cond ((member item '(&optional &key &allow-other-keys &aux))
             (setf variable-arity-p t)
             (return (values (nreverse required) t)))
            ((member item lambda-list-keywords)
             (unsupported :entry-domain
                          "Entry ~S uses unsupported lambda-list keyword ~S." name item))
            ((symbolp item)
             (push item required))
            (t (unsupported :entry-domain
                            "Entry ~S has invalid parameter ~S." name item))))))

(defun emit-functions (build)
  (let ((opt-decls (build-optimize-declarations build)))
    (dolist (form (build-forms build))
      (when (eq (first form) 'defun)
        (destructuring-bind (operator name lambda-list &rest body) form
          (declare (ignore operator))
          (multiple-value-bind (prefix executable) (body-parts body)
            (let* ((entryp (member name (getf (build-declaration build) :entries) :test #'equal))
                   (domains (second (assoc name (getf (build-declaration build) :external-domains) :test #'equal)))
                   (checks
                     (when entryp
                       (multiple-value-bind (required variable-arity-p)
                           (entry-required-parameters name lambda-list)
                         (declare (ignore variable-arity-p))
                         (unless (= (length required) (length domains))
                           (unsupported :entry-domain
                                        "Entry ~S needs one declared domain per required parameter." name))
                         (loop for variable in required for domain in domains
                               collect `(unless ,(entry-domain-test build domain variable)
                                           (error 'type-error :datum ,variable :expected-type ',domain))))))
                   (lambda-form
                     (rewrite-form build
                                   `(lambda ,lambda-list ,@opt-decls ,@prefix
                                       ,(source-block-form name (append checks executable)))
                                   :closed)))
              (emit-form build (list* 'defun (closed-name build name) (rest lambda-form)))))))
      ;; Keep source initialization order: constants must be established before
      ;; compiling their users, and their initializers may call earlier helpers.
      (when (member (first form) '(defvar defparameter defconstant))
        (emit-form build (list* (first form) (closed-name build (second form))
                               (when (cddr form)
                                 (cons (rewrite-form build (third form) :closed) (cdddr form)))))))))
