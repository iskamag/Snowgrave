(in-package #:snowgrave)

;;; Keep the binding transformation independent of the host's compiler and
;;; walker representation. CL-FORM-TYPES supplies lexical traversal through
;;; the portable CL-ENVIRONMENTS interface; no inferred compiler IR is used.
(defvar *source-local-functions* nil)
(defvar *unit-macro-expanders* nil)
(defvar *source-struct-accessors* nil)

(defparameter *standard-native-places*
  '(aref svref sbit bit gethash elt char schar row-major-aref fill-pointer
    car cdr first second third fourth fifth sixth seventh eighth ninth tenth rest))

(defun source-struct-accessor-place-p (name env)
  (declare (ignore env))
  (and *source-struct-accessors* (symbolp name)
       (gethash name *source-struct-accessors*)
       (not (member name *source-local-functions* :test #'equal))))

(defun restore-native-place (form)
  ;; SETF expansions may use setter functions that other hosts do not define.
  ;; Preserve the expansion's value-first operand order with fresh temporaries.
  (if (and (consp form) (eq (first form) 'funcall)
           (consp (second form)) (eq (caadr form) 'function)
           (consp (cadadr form)) (eq (first (cadadr form)) 'setf)
           (or (member (second (cadadr form)) *standard-native-places*)
               (and *source-struct-accessors*
                    (gethash (second (cadadr form)) *source-struct-accessors*))))
      (let ((arguments (loop repeat (length (cddr form)) collect (gensym "STORE"))))
        `(let ,(mapcar #'list arguments (cddr form))
           (setf (,(second (cadadr form)) ,@(rest arguments)) ,(first arguments))))
      form))

(defun source-local-function-p (name environment)
  (or (and environment (member name *source-local-functions* :test #'equal))
      ;; The CLTL2 compatibility API on some hosts only accepts symbol names.
      ;; SETF lexical names are tracked by the standard FLET/LABELS contours.
      (and (symbolp name) (nth-value 1 (cl-environments:function-information name environment)))))

(defun source-lexical-variable-p (name environment)
  (eq (cl-environments:variable-information name environment) :lexical))

(defun expand-symbol-macro-place (node env)
  "Expand lexical/global symbol-macro places once per step until a non-macro place appears."
  (loop while (symbolp node) do
    (multiple-value-bind (expanded changed) (cl-environments:macroexpand-1 node env)
      (if changed (setf node expanded) (return))))
  node)

(defun protect-record-places (form env)
  ;; Let the host implement modifying macros, but present SLOT-VALUE as an
  ;; ordinary functional place. Their expansions then retain a portable SETF
  ;; function call instead of embedding the host's private CLOS writer.
  (labels ((place (node)
             (setf node (expand-symbol-macro-place node env))
             (cond ((atom node) node)
                   ((eq (first node) 'quote) node)
                   (t (cons (if (eq (first node) 'slot-value) '%source-slot-value (first node))
                            (mapcar #'place (rest node)))))))
    (when (consp form)
      (case (first form)
        ((incf decf pop) (list* (first form) (place (second form)) (cddr form)))
        ((push pushnew) (list* (first form) (second form) (place (third form)) (cdddr form)))
        ((rotatef) (cons (first form) (mapcar #'place (rest form))))
        ((shiftf) (append (list (first form)) (mapcar #'place (butlast (rest form))) (last form)))
        ((psetf) (cons (first form) (loop for (target value) on (rest form) by #'cddr
                                        append (list (place target) value))))))))

(defun restore-record-place (form)
  (cond ((and (consp form) (eq (first form) '%source-slot-value))
         (cons 'slot-value (rest form)))
        ((and (consp form) (eq (first form) 'funcall)
              (equal (second form) '(function (setf %source-slot-value))))
         (let ((value (gensym "NEW")) (object (gensym "OBJECT")) (slot (gensym "SLOT")))
           `(let* ((,value ,(third form)) (,object ,(fourth form)) (,slot ,(fifth form)))
              (setf (slot-value ,object ,(if (and (consp (fifth form)) (eq (car (fifth form)) 'quote))
                                            (fifth form) slot)) ,value))))
        (t form)))

(defun expand-portable-case (operator keyform clauses)
  "Expand CASE/ECASE portably into LET/IF/EQL without host-private hash helpers."
  (let ((ecasep (eq operator 'ecase))
        (key (gensym "CASE-KEY"))
        (all-keys nil))
    (labels ((key-test (keys)
               (cond ((null keys) nil)
                     ((consp keys)
                      (dolist (k keys) (push k all-keys))
                      (reduce (lambda (k rest)
                                (if rest `(if (eql ,key ',k) t ,rest) `(eql ,key ',k)))
                              keys :from-end t :initial-value nil))
                     (t
                      (push keys all-keys)
                      `(eql ,key ',keys))))
             (build (remaining)
               (if (null remaining)
                   (if ecasep
                       `(error 'type-error :datum ,key
                                           :expected-type '(member ,@(nreverse all-keys)))
                       nil)
                   (let* ((clause (first remaining))
                          (keys (first clause))
                          (forms (rest clause))
                          (then-form (if (rest forms) `(progn ,@forms) (first forms))))
                     (if (and (not ecasep) (null (rest remaining))
                              (member keys '(t otherwise)))
                         then-form
                         (let ((test (key-test keys))
                               (else-form (build (rest remaining))))
                           (if test `(if ,test ,then-form ,else-form) else-form)))))))
      `(let ((,key ,keyform)) ,(build clauses)))))

(defun walk-standard-control (form environment function)
  ;; These standard forms carry condition/restart bindings. Preserve their
  ;; portable syntax instead of expanding the host's condition machinery.
  (labels ((walk (node) (walk-source-form node environment function))
           (body (forms) (rest (walk (cons 'locally forms))))
           (binding-body (lambda-list forms)
             (rest (walk (list* 'lambda lambda-list forms)))))
    (case (first form)
      ((case ecase)
       (values (walk (expand-portable-case (first form) (second form) (cddr form))) t))
      (multiple-value-bind
       ;; Keep the standard binding form visible to the target compiler.
       ;; Some hosts expand it into a heap-allocated closure under MVCALL.
       (let ((bound (binding-body (second form) (cdddr form))))
         (values `(multiple-value-bind ,(first bound) ,(walk (third form)) ,@(rest bound)) t)))
      ((handler-bind restart-bind)
       (values `(,(first form)
                 ,(loop for (name value . options) in (second form)
                        collect `(,name ,(walk value)
                                       ,@(loop for (key value) on options by #'cddr append (list key (walk value)))))
                 ,@(body (cddr form))) t))
      (handler-case
       (values `(handler-case ,(walk (second form))
                  ,@(loop for (type lambda-list . forms) in (cddr form)
                          collect (cons type (binding-body lambda-list forms)))) t))
      (restart-case
       (values `(restart-case ,(walk (second form))
                  ,@(loop for (name lambda-list . forms) in (cddr form)
                          collect (let ((options nil))
                                    (loop while (keywordp (first forms))
                                          do (push (pop forms) options) (push (walk (pop forms)) options))
                                    (let ((body (binding-body lambda-list forms)))
                                      `(,name ,(first body) ,@(nreverse options) ,@(rest body)))))) t))
      (assert
       (values `(assert ,(walk (second form))
                  ,(mapcar #'walk (third form)) ,@(mapcar #'walk (cdddr form))) t))
      ((dotimes %dotimes)
       ;; Preserve DOTIMES portably so configured specialization can statically
       ;; unroll constant-bound loops (e.g. over sealed component vectors) while
       ;; lowering runtime-bound loops without host-private macro expansions.
       (let* ((taggedp (eq (first form) '%dotimes))
              (bname (when taggedp (second form)))
              (spec (if taggedp (third form) (second form)))
              (body (if taggedp (cdddr form) (cddr form))))
         (destructuring-bind (var count-form &optional (result-form nil result-supplied-p)) spec
           (multiple-value-bind (decls exec) (body-parts body)
             (let* ((specialp (some (lambda (d)
                                      (and (consp d) (eq (first d) 'declare)
                                           (some (lambda (s)
                                                   (and (consp s) (eq (first s) 'special)
                                                        (member var (rest s) :test #'eq)))
                                                 (rest d))))
                                    decls))
                    (inner (if specialp environment
                               (cl-environments:augment-environment environment :variable (list var))))
                    (walked-count (walk count-form))
                    (walked-body (mapcar (lambda (item)
                                           (if (atom item) item
                                               (walk-source-form item inner function)))
                                         exec))
                    (walked-result (when result-supplied-p
                                     (walk-source-form result-form inner function)))
                    (new-spec `(,var ,walked-count ,@(when result-supplied-p (list walked-result)))))
               (values (if taggedp
                           `(%dotimes ,bname ,new-spec ,@decls ,@walked-body)
                           `(dotimes ,new-spec ,@decls ,@walked-body))
                       t))))))
      (dolist
       ;; Normalize DOLIST with an immutable outer empty-list guard so configured
       ;; specialization folds (DOLIST (x NIL) ...) without walking the dead body.
       (destructuring-bind (var list-form &optional result-form) (second form)
         (let ((init-var (gensym "LIST-INIT"))
               (list-var (gensym "LIST"))
               (next-tag (gensym "NEXT"))
               (decls nil) (exec (cddr form)))
           (loop while (and (consp (first exec)) (eq (caar exec) 'declare))
                 do (push (pop exec) decls))
           (setf decls (nreverse decls))
           (let ((special-decls
                   (loop for d in decls
                         for specs = (remove-if-not (lambda (s) (and (consp s) (eq (first s) 'special))) (rest d))
                         when specs collect (cons 'declare specs))))
             (values
              (walk
               `(block nil
                  (let ((,init-var ,list-form))
                    (when ,init-var
                      (let ((,list-var ,init-var))
                        (tagbody
                          ,next-tag
                          (let ((,var (car ,list-var)))
                            ,@decls
                            ,@exec)
                          (setq ,list-var (cdr ,list-var))
                          (unless (endp ,list-var) (go ,next-tag)))))
                    (let ((,var nil))
                      ,@special-decls
                      (declare (ignorable ,var))
                      ,result-form))))
              t)))))
      (check-type
       (let ((place (second form)))
         (values `(check-type ,(if (symbolp place)
                                   (multiple-value-bind (replacement stop)
                                       (funcall function place :set environment)
                                     (declare (ignore stop))
                                     replacement)
                                   (walk place))
                              ,(third form) ,@(cdddr form))
                 t))))))

(defun walk-source-form (form environment function)
  (labels ((visit (node env)
             (setf node (restore-native-place (restore-record-place (normalize-host-expression node))))
             (when (and *unit-macro-expanders*
                        (consp node) (symbolp (first node))
                        (not (special-operator-p (first node)))
                        (not (source-local-function-p (first node) env)))
               (let ((expander (cdr (assoc (first node) *unit-macro-expanders* :test #'eq))))
                 (when expander
                   (return-from visit
                     (values (walk-source-form (funcall expander node env) env function) t)))))
             (let ((protected (protect-record-places node env)))
               (when (and protected (not (equal protected node)))
                 (return-from visit (values (walk-source-form protected env function) t))))
             (multiple-value-bind (replacement stop) (funcall function node :eval env)
               (when stop (return-from visit (values replacement t)))
               (when (consp replacement)
                 (multiple-value-bind (control handled) (walk-standard-control replacement env function)
                   (when handled (return-from visit (values control t)))))
               (cond
                 ((and (consp replacement) (member (first replacement) '(flet labels)))
                  (let* ((names (mapcar #'first (second replacement)))
                         (inner (cl-environments:augment-environment env :function names))
                         (definitions
                           (loop for definition in (second replacement)
                                 collect
                                 (let ((*source-local-functions*
                                         (if (eq (first replacement) 'labels)
                                             (append names *source-local-functions*) *source-local-functions*)))
                                   (cons (first definition)
                                         (rest (walk-source-form (cons 'lambda (rest definition))
                                                                 (if (eq (first replacement) 'labels) inner env)
                                                                 function)))))))
                    (let ((*source-local-functions* (append names *source-local-functions*)))
                      (values `(,(first replacement) ,definitions
                                 ,@(rest (walk-source-form (cons 'locally (cddr replacement)) inner function))) t))))
                 ((and (consp replacement) (eq (first replacement) 'setq))
                  (values `(progn
                             ,@(loop for (name value) on (rest replacement) by #'cddr
                                     collect
                                     (multiple-value-bind (expanded changed)
                                         (cl-environments:macroexpand-1 name env)
                                       (if changed
                                           (walk-source-form `(setf ,expanded ,value) env function)
                                           `(setq ,(funcall function name :set env)
                                                  ,(walk-source-form value env function)))))) t))
                 ((and (consp replacement) (eq (first replacement) 'setf)
                       (loop for (place nil) on (rest replacement) by #'cddr
                             for expanded = (expand-symbol-macro-place place env)
                             thereis (and (consp expanded)
                                          (or (eq (first expanded) 'slot-value)
                                              (member (first expanded) *standard-native-places*)
                                              (source-struct-accessor-place-p (first expanded) env)))))
                  ;; Keep standard places and owned DEFSTRUCT accessors visible to
                  ;; the closing pass instead of invoking host-private SETF expanders.
                  (values `(progn
                             ,@(loop for (place value) on (rest replacement) by #'cddr
                                     for expanded = (expand-symbol-macro-place place env)
                                     collect
                                     (if (and (consp expanded)
                                              (or (eq (first expanded) 'slot-value)
                                                  (member (first expanded) *standard-native-places*)
                                                  (source-struct-accessor-place-p (first expanded) env)))
                                         `(setf (,(first expanded)
                                                 ,@(mapcar (lambda (part) (walk-source-form part env function))
                                                           (rest expanded)))
                                                ,(walk-source-form value env function))
                                         (walk-source-form `(setf ,place ,value) env function)))) t))
                 ((and (consp replacement) (eq (first replacement) 'function)
                       (consp (second replacement)) (eq (caadr replacement) 'lambda))
                  (multiple-value-bind (lambda-form done)
                      (funcall function (second replacement) :eval env)
                    (values (list 'function lambda-form) done)))
                 (t replacement)))))
    (if (and (consp form) (eq (first form) 'lambda))
        (second (cl-form-types.walker:walk-form #'visit (list 'function form) environment))
        (cl-form-types.walker:walk-form #'visit form environment))))
