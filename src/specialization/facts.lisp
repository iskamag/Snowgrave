(in-package #:snowgrave)

;;; Facts describe declared types and sealed identities; mutable fields are never sampled.

(defvar *block-return-facts* nil)
(defvar *dynamic-handler-assigned* nil)

;; Extending a contour pushes bindings onto its own slots; outer lists stay shared and unchanged.
(defstruct (lexical-facts (:conc-name env-)) variables functions)
(defstruct env-binding name id fact)
(defstruct lambda-source form environment)

(defstruct fact (type t) value known role-values vector-role-values callable (owned-callable nil :type boolean)
           (mutable nil) (declared-type t) (refinement nil) (values-facts nil)
           (observed-types nil) (observed-vector-types nil))

(defstruct specialization name fact source (referenced nil :type boolean))

(defstruct local-source name definition environment scope)

(defstruct local-scope (definitions nil) (cache (make-hash-table :test #'equal)))

(defun copy-immutable-fact (fact)
  (let ((copy (copy-fact fact)))
    (setf (fact-mutable copy) nil
          (fact-declared-type copy) t
          (fact-refinement copy) nil
          (fact-values-facts copy) nil)
    copy))

(defun widen-linear-bindings (environment)
  (make-lexical-facts
   :functions (env-functions environment)
   :variables (loop for binding in (env-variables environment)
                    for fact = (env-binding-fact binding)
                    collect (if (member (fact-mutable fact) '(:linear :nonlinear) :test #'eq)
                                (let ((declared (fact-declared-type fact)))
                                  (make-env-binding
                                   :name (env-binding-name binding)
                                   :id (env-binding-id binding)
                                   :fact (make-fact :type declared
                                                    :mutable :nonlinear
                                                    :declared-type declared)))
                                binding))))

(defun widen-nonlinear-bindings (environment &optional (vars :all))
  (if (null vars)
      (copy-lexical-facts environment)
      (make-lexical-facts
       :functions (env-functions environment)
       :variables (loop for binding in (env-variables environment)
                        for fact = (env-binding-fact binding)
                        collect (if (and (eq (fact-mutable fact) :nonlinear)
                                         (or (eq vars :all)
                                             (member (env-binding-name binding) vars :test #'eq))
                                         (not (equal (fact-type fact) (fact-declared-type fact))))
                                    (let ((declared (fact-declared-type fact)))
                                      (make-env-binding
                                       :name (env-binding-name binding)
                                       :id (env-binding-id binding)
                                       :fact (make-fact :type declared
                                                        :mutable :nonlinear
                                                        :declared-type declared)))
                                    binding)))))

(defun widen-nonlinear-in-place (environment &optional (vars :all))
  (unless (null vars)
    (setf (env-variables environment)
          (env-variables (widen-nonlinear-bindings environment vars))))
  environment)

(defun merge-assigned-vars (left right)
  (cond ((or (eq left :all) (eq right :all)) :all)
        ((null left) right)
        ((null right) left)
        (t (union left right :test #'eq))))

(defun var-in-assigned-p (var assigned)
  (or (eq assigned :all)
      (not (null (member var assigned :test #'eq)))))

(defun callable-assigned-variables (callable &optional visited)
  "Conservatively collect lexical variable names assigned by invoking CALLABLE
(a LOCAL-SOURCE or LAMBDA-SOURCE), transitively through captured local functions
and downward closures. Returns a list of variable names, or :ALL if an unknown
callable or opaque indirect call may be reached."
  (cond
    ((member callable visited :test #'eq) nil)
    ((or (local-source-p callable) (lambda-source-p callable))
     (let* ((form (if (local-source-p callable)
                      (cons 'lambda (local-source-definition callable))
                      (lambda-source-form callable)))
            (env (if (local-source-p callable)
                     (local-source-environment callable)
                     (lambda-source-environment callable)))
            (next-visited (cons callable visited))
            (result (assigned-source-variables form)))
       (labels ((add (vars)
                  (setf result (merge-assigned-vars result vars)))
                (check-fn-ref (name)
                  (let ((local (cdr (assoc name (env-functions env) :test #'equal))))
                    (when local
                      (add (callable-assigned-variables local next-visited)))))
                (walk-ll (ll)
                  (dolist (item ll)
                    (when (and (consp item) (consp (rest item)))
                      (walk (second item)))))
                (walk (node)
                  (when (eq result :all) (return-from walk))
                  (cond
                    ((symbolp node)
                     (let ((fact (env-variable-fact env node)))
                       (when fact
                         (cond ((downward-closure-fact-p fact)
                                (add (callable-assigned-variables (fact-callable fact) next-visited)))
                               ((and (fact-callable fact) (function-name-p (fact-callable fact)))
                                nil)
                               ((or (fact-callable fact)
                                    (fact-owned-callable fact)
                                    (and (not (eq (fact-type fact) t))
                                         (subtypep (fact-type fact) 'function)))
                                (setf result :all))))))
                    ((consp node)
                     (let ((head (first node)))
                       (case head
                         ((quote load-time-value declare go) nil)
                         (function
                          (let ((target (second node)))
                            (cond ((and (consp target) (eq (first target) 'lambda))
                                   (walk target))
                                  ((function-name-p target)
                                   (check-fn-ref target)))))
                         ((let let*)
                          (dolist (b (second node))
                            (when (consp b) (walk (second b))))
                          (dolist (sub (cddr node)) (walk sub)))
                         ((flet labels)
                          (dolist (fn (second node))
                            (walk-ll (second fn))
                            (dolist (sub (cddr fn)) (walk sub)))
                          (dolist (sub (cddr node)) (walk sub)))
                         (lambda
                          (walk-ll (second node))
                          (dolist (sub (cddr node)) (walk sub)))
                         ((setq setf)
                          (loop for (place val) on (rest node) by #'cddr
                                do (when (consp place)
                                     (dolist (sub (rest place)) (walk sub)))
                                   (walk val)))
                         (multiple-value-bind
                          (walk (third node))
                          (dolist (sub (cdddr node)) (walk sub)))
                         ((the return-from)
                          (walk (third node)))
                         (block
                          (dolist (sub (cddr node)) (walk sub)))
                         (tagbody
                          (dolist (sub (rest node))
                            (unless (atom sub) (walk sub))))
                         ((dotimes %dotimes)
                          (let* ((taggedp (eq head '%dotimes))
                                 (spec (if taggedp (third node) (second node)))
                                 (body (if taggedp (cdddr node) (cddr node))))
                            (walk (second spec))
                            (when (consp (cddr spec)) (walk (third spec)))
                            (dolist (sub (nth-value 1 (body-parts body)))
                              (unless (atom sub) (walk sub)))))
                         ((handler-bind restart-bind)
                          (dolist (b (second node))
                            (dolist (sub (rest b)) (walk sub)))
                          (dolist (sub (cddr node)) (walk sub)))
                         ((handler-case restart-case)
                          (walk (second node))
                          (dolist (clause (cddr node))
                            (walk-ll (second clause))
                            (dolist (sub (cddr clause)) (walk sub))))
                         (otherwise
                          (cond ((consp head) (walk head))
                                ((function-name-p head) (check-fn-ref head)))
                          (dolist (sub (rest node)) (walk sub)))))))))
         (walk form))
       result))
    (t :all)))

(defun call-assigned-variables (callee arg-facts)
  "Collect lexical variables that calling CALLEE (a LOCAL-SOURCE, LAMBDA-SOURCE,
or NIL for a known global function) with ARG-FACTS may assign. Returns a list
of variable names or :ALL."
  (let ((result (merge-assigned-vars *dynamic-handler-assigned*
                                     (if callee (callable-assigned-variables callee) nil))))
    (dolist (f arg-facts result)
      (when (eq result :all) (return :all))
      (cond ((downward-closure-fact-p f)
             (setf result (merge-assigned-vars result (callable-assigned-variables (fact-callable f)))))
            ((and (fact-callable f) (function-name-p (fact-callable f)))
             nil)
            ((or (fact-callable f) (fact-owned-callable f))
             (setf result :all))))))

(defun primary-values-type (type)
  (if (and (consp type) (eq (first type) 'values))
      (let ((parts (rest type)))
        (cond ((null parts) 'null)
              ((eq (first parts) '&optional)
               (let ((opt (second parts)))
                 (if (or (null opt) (member opt lambda-list-keywords) (eq opt '*))
                     t
                     (type-union opt 'null))))
              ((eq (first parts) '&rest)
               (let ((rest-type (second parts)))
                 (if (or (null rest-type) (eq rest-type '*))
                     t
                     (type-union rest-type 'null))))
              ((or (member (first parts) lambda-list-keywords) (eq (first parts) '*))
               t)
              (t (first parts))))
      type))

(defun type-subtract (type excluded)
  (cond ((subtypep type excluded) nil)
        ((and (consp type) (eq (first type) 'or))
         (let ((remaining (remove-if (lambda (arm) (subtypep arm excluded)) (rest type))))
           (cond ((null remaining) nil)
                 ((null (rest remaining)) (first remaining))
                 (t (cons 'or remaining)))))
        ((eq type t) `(not ,excluded))
        (t `(and ,type (not ,excluded)))))

(defun type-union (left right)
  (cond ((equal left right) left)
        ((subtypep left right) right)
        ((subtypep right left) left)
        (t (let ((arms (remove-duplicates
                        (append (if (and (consp left) (eq (first left) 'or)) (rest left) (list left))
                                (if (and (consp right) (eq (first right) 'or)) (rest right) (list right)))
                        :test #'equal)))
             (if (null (rest arms)) (first arms) (cons 'or arms))))))

(defun refined-type (previous type)
  (cond ((and (consp type) (eq (first type) 'not) (= (length type) 2))
         (type-subtract previous (second type)))
        ((subtypep previous type) previous)
        ((subtypep type previous) type)
        (t `(and ,previous ,type))))

(defun refined-fact-type (fact type)
  (refined-type (fact-type fact) type))

(defun env-lookup (environment name)
  (find name (env-variables environment) :key #'env-binding-name :test #'eq))

(defun env-variable-fact (environment name)
  (let ((binding (env-lookup environment name)))
    (and binding (env-binding-fact binding))))

(defun env-bind (environment name fact)
  (push (make-env-binding :name name :id (gensym "BIND") :fact fact)
        (env-variables environment)))

(defun env-update (environment name new-fact)
  (let ((bindings (env-variables environment))
        (updated nil))
    (setf (env-variables environment)
          (loop for binding in bindings
                collect (if (and (not updated) (eq (env-binding-name binding) name))
                            (progn (setf updated t)
                                   (make-env-binding :name name :id (env-binding-id binding) :fact new-fact))
                            binding)))))

(defun env-join-variables (configuration base-vars then-vars else-vars assigned-vars)
  (loop for base in base-vars
        for name = (env-binding-name base)
        for base-fact = (env-binding-fact base)
        for mut = (fact-mutable base-fact)
        collect
        (if (and (member mut '(:linear :nonlinear) :test #'eq)
                 (member name assigned-vars :test #'eq))
            (let* ((id (env-binding-id base))
                   (then-binding (find id then-vars :key #'env-binding-id :test #'eq))
                   (else-binding (find id else-vars :key #'env-binding-id :test #'eq))
                   (then-fact (if then-binding (env-binding-fact then-binding) base-fact))
                   (else-fact (if else-binding (env-binding-fact else-binding) base-fact)))
              (if (and (eq then-fact base-fact) (eq else-fact base-fact))
                  base
                  (let* ((joined (fact-union configuration then-fact else-fact))
                         (declared (fact-declared-type base-fact)))
                    (make-env-binding
                     :name name :id id
                     :fact (make-fact :type (refined-type (fact-type joined) declared)
                                      :vector-role-values (fact-vector-role-values joined)
                                      :observed-types (fact-observed-types joined)
                                      :observed-vector-types (fact-observed-vector-types joined)
                                      :owned-callable (fact-owned-callable joined)
                                      :mutable mut
                                      :declared-type declared)))))
            base)))

(defun env-sync-outer (outer inner assigned-vars)
  (let ((inner-vars (env-variables inner)))
    (setf (env-variables outer)
          (loop for base in (env-variables outer)
                for name = (env-binding-name base)
                for base-fact = (env-binding-fact base)
                for mut = (fact-mutable base-fact)
                collect
                (if (or (eq mut :nonlinear)
                        (and (eq mut :linear)
                             (member name assigned-vars :test #'eq)))
                    (let ((matched (find (env-binding-id base) inner-vars :key #'env-binding-id :test #'eq)))
                      (if (and matched (not (eq (env-binding-fact matched) base-fact)))
                          (let ((declared (fact-declared-type base-fact))
                                (in-fact (env-binding-fact matched)))
                            (make-env-binding
                             :name name :id (env-binding-id base)
                             :fact (make-fact :type (refined-type (fact-type in-fact) declared)
                                              :vector-role-values (fact-vector-role-values in-fact)
                                              :observed-types (fact-observed-types in-fact)
                                              :observed-vector-types (fact-observed-vector-types in-fact)
                                              :owned-callable (fact-owned-callable in-fact)
                                              :mutable mut
                                              :declared-type declared)))
                          base))
                    base)))))

(defun configuration-plan (configuration)
  (closed-unit-plan (configuration-unit configuration)))

(defun record-configuration-mutation (configuration field receiver)
  (let* ((table (configuration-mutations configuration))
         (dependency (or (gethash field table)
                         (setf (gethash field table) (make-mutation-dependency)))))
    (if (fact-known receiver)
        (pushnew (fact-value receiver) (mutation-dependency-owners dependency) :test #'eq)
        (setf (mutation-dependency-unknown dependency) t))))

(defun literal-fact (value)
  (let ((callable (and (functionp value) value)))
    (make-fact :type (portable-value-type value)
               :value value :known t :callable callable
               :owned-callable (not (null callable)))))

(defun fact-function-designator (fact)
  (or (fact-callable fact)
      (and (fact-known fact) (symbolp (fact-value fact)) (fact-value fact))))

(defun fact-identity-key (configuration value)
  (if (or (symbolp value) (numberp value) (characterp value)) value
      (or (gethash value (configuration-identities configuration))
          (setf (gethash value (configuration-identities configuration)) (gensym "IDENTITY")))))

(defun downward-closure-fact-p (fact)
  (let ((callable (fact-callable fact)))
    (or (lambda-source-p callable) (local-source-p callable))))

(defun fact-key (configuration fact)
  (let ((callable (fact-callable fact)))
    (list (fact-type fact) (fact-known fact)
          (when (fact-known fact)
            (fact-identity-key configuration (fact-value fact)))
          (when (fact-role-values fact)
            (mapcar (lambda (v) (fact-identity-key configuration v)) (fact-role-values fact)))
          (when (fact-vector-role-values fact)
            (mapcar (lambda (v) (fact-identity-key configuration v)) (fact-vector-role-values fact)))
          (fact-observed-types fact)
          (fact-observed-vector-types fact)
          ;; Compare lambda syntax within the same contour. Do not descend into
          ;; lexical records: recursive LABELS scopes can contain cycles.
          (cond ((lambda-source-p callable)
                 (list (lambda-source-form callable) (lambda-source-environment callable)))
                ((local-source-p callable)
                 (fact-identity-key configuration callable))
                (t callable))
          (fact-owned-callable fact))))

(defun fact-values-union (configuration left right)
  (let ((lv (fact-values-facts left))
        (rv (fact-values-facts right)))
    (when (and lv rv)
      (let* ((ll (if (eq lv :zero) nil lv))
             (rl (if (eq rv :zero) nil rv))
             (n (max (length ll) (length rl))))
        (if (zerop n)
            :zero
            (loop for i below n
                  for lf = (or (nth i ll) (literal-fact nil))
                  for rf = (or (nth i rl) (literal-fact nil))
                  collect (copy-immutable-fact (fact-union configuration lf rf))))))))

(defun fact-vector-role-union (left right)
  (labels ((fact-candidates (fact)
             (cond ((subtypep (fact-type fact) 'null)
                    (values nil t))
                   ((fact-vector-role-values fact)
                    (values (fact-vector-role-values fact) t))
                   ((fact-role-values fact)
                    (values (remove nil (fact-role-values fact)) t))
                   ((fact-known fact)
                    (let ((v (fact-value fact)))
                      (values (if (null v) nil (list v)) t)))
                   (t (values nil nil)))))
    (multiple-value-bind (lv lok) (fact-candidates left)
      (multiple-value-bind (rv rok) (fact-candidates right)
        (when (and lok rok (or lv rv))
          (remove-duplicates (append lv rv) :test #'eq))))))

(defun fact-observed-types-union (left right)
  (let ((lt (fact-observed-types left))
        (rt (fact-observed-types right)))
    (when (or lt rt)
      (remove-duplicates (append lt rt) :test #'equal))))

(defun fact-observed-vector-types-union (left right)
  (let ((lt (fact-observed-vector-types left))
        (rt (fact-observed-vector-types right)))
    (when (or lt rt)
      (remove-duplicates (append lt rt) :test #'equal))))

(defun fact-union (configuration left right)
  (if (and (equal (fact-key configuration left) (fact-key configuration right))
           (null (fact-values-facts left))
           (null (fact-values-facts right)))
      left
      (make-fact :type (type-union (fact-type left) (fact-type right))
                 :vector-role-values (fact-vector-role-union left right)
                 :observed-types (fact-observed-types-union left right)
                 :observed-vector-types (fact-observed-vector-types-union left right)
                 :owned-callable (or (fact-owned-callable left) (fact-owned-callable right))
                 :values-facts (fact-values-union configuration left right))))

(defun audit-callable-transfer (configuration fact destination)
  ;; Lost type/value facts must not hide a reference to an unspecialized function.
  (let ((callee (fact-callable fact))
        (plan (configuration-plan configuration)))
    (when (or (fact-owned-callable fact)
              (and callee
                   (or (not (function-name-p callee))
                       (gethash callee (configuration-functions configuration))
                       (member callee (unit-plan-construction-functions plan) :test #'equal))))
      (unsupported :configuration-indirect-call
                   "Owned function value escapes through ~S." destination))))

(defun canonical-source (form)
  (let ((*source-struct-accessors*
          (when *configuration*
            (unit-plan-struct-accessor-table (configuration-plan *configuration*)))))
    (walk-source-form form nil (lambda (node context environment)
                                 (declare (ignore context environment)) node))))

(defun authored-load-time-value-p (form)
  (and (consp form) (not (eq (first form) 'quote))
       (or (eq (first form) 'load-time-value)
           (some #'authored-load-time-value-p form))))

(defun assigned-source-variables (form)
  ;; Over-approximating assignments is safe: a shadowed name can lose a fact,
  ;; but a mutable binding must never retain its incoming value/type promise.
  (let ((names nil))
    (walk-source-form form nil
      (lambda (node context environment)
        (declare (ignore environment))
        (when (and (eq context :set) (symbolp node)) (pushnew node names))
        node))
    names))

(defun declared-special-variables (body)
  (multiple-value-bind (prefix forms) (body-parts body)
    (declare (ignore forms))
    (loop for declaration in prefix when (consp declaration) append
      (loop for spec in (rest declaration) when (eq (first spec) 'special) append (rest spec)))))

(defun unstable-source-variables (configuration form body)
  (append (assigned-source-variables form) (declared-special-variables body)
          (unit-plan-special-variables (configuration-plan configuration))))

(defun nonlinear-assigned-variables (form)
  ;; Assignments inside loops, closures, handlers, unwind-protect, or a block
  ;; with RETURN-FROM fall back to conservative unknown facts.
  (let ((names nil))
    (labels ((mark-all (node)
               (dolist (name (assigned-source-variables node))
                 (pushnew name names)))
             (walk-list (forms)
               (dolist (sub forms) (walk sub)))
             (walk (node)
               (when (consp node)
                 (case (first node)
                   ((quote load-time-value go declare) nil)
                   (function
                    (when (and (consp (second node)) (eq (first (second node)) 'lambda))
                      (mark-all (second node))))
                   ((lambda tagbody dotimes %dotimes unwind-protect handler-case handler-bind restart-case restart-bind catch)
                    (mark-all node))
                   (block
                    (if (source-return-p (second node) (cddr node))
                        (mark-all node)
                        (walk-list (cddr node))))
                   ((flet labels)
                    (dolist (fn (second node))
                      (mark-all `(lambda ,(second fn) ,@(cddr fn))))
                    (walk-list (cddr node)))
                   ((let let*)
                    (dolist (binding (second node))
                      (when (consp binding) (walk (second binding))))
                    (walk-list (cddr node)))
                   (setq
                    (loop for (nil val) on (rest node) by #'cddr
                          do (walk val)))
                   (setf
                    (loop for (place val) on (rest node) by #'cddr
                          do (when (consp place) (walk-list (rest place)))
                             (walk val)))
                   (multiple-value-bind
                    (walk (third node))
                    (walk-list (cdddr node)))
                   ((the return-from)
                    (walk (third node)))
                   (check-type
                    (if (symbolp (second node))
                        (pushnew (second node) names)
                        (walk (second node))))
                   (assert
                    (walk (second node))
                    (walk-list (cdddr node)))
                   (otherwise
                    (when (consp (first node)) (mark-all (first node)))
                    (walk-list (rest node)))))))
      (walk form))
    names))

(defun special-variable-p (configuration name)
  (or (not (null (member name (unit-plan-special-variables (configuration-plan configuration)) :test #'eq)))
      (eq (cl-environments:variable-information name nil) :special)))

(defun nonlinear-unstable-variables (configuration form body)
  (append (nonlinear-assigned-variables form) (declared-special-variables body)
          (unit-plan-special-variables (configuration-plan configuration))))

(defun source-return-p (name form)
  (and (consp form) (not (eq (first form) 'quote))
       (or (and (eq (first form) 'return-from) (eq (second form) name))
           (some (lambda (part) (source-return-p name part)) form))))
