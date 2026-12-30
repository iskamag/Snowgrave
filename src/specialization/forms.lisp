(in-package #:snowgrave)

;;; Each form handler returns source and a conservative result fact. The
;;; dispatcher preserves the distinction between lexical function references,
;;; direct local calls, native calls, and unsupported special operators.

(defun specialize-arguments (configuration forms environment)
  (let ((arguments nil)
        (facts nil))
    (dolist (form forms)
      (multiple-value-bind (source fact)
          (specialize-form configuration form environment)
        (push source arguments)
        (push fact facts)))
    (values (nreverse arguments) (nreverse facts))))

(defun specialize-function-reference-form (configuration form environment)
  (let* ((target (second form))
         (namedp (function-name-p target))
         (local (and namedp (cdr (assoc target (env-functions environment) :test #'equal))))
         (plan (configuration-plan configuration)))
    (cond
      (local
       ;; Downward lexical reference to a local FLET/LABELS function: carries its
       ;; local-source fact and emits NIL (0 bytes) while escaping uses are rejected.
       (values nil (make-fact :type 'function :owned-callable t :callable local)))
      ((not namedp)
       ;; Downward lexical (LAMBDA ...) closure: carries its lambda-source fact and
       ;; emits NIL (0 bytes) so no unspecialized closure is ever allocated or reached.
       (values nil
               (make-fact :type 'function :owned-callable t
                          :callable (make-lambda-source :form target
                                                        :environment (widen-linear-bindings environment)))))
      (t
       (values form
               (make-fact :type 'function
                          :owned-callable (not (null (or (gethash target (configuration-functions configuration))
                                                         (member target (unit-plan-construction-functions plan)
                                                                 :test #'equal))))
                          :callable target))))))

(defun specialize-let-form (configuration form environment)
  (let* ((parallelp (eq (first form) 'let))
         (assigned (assigned-source-variables form))
         (body-assigned (assigned-source-variables (cons 'progn (nth-value 1 (body-parts (cddr form))))))
         (nonlinear (nonlinear-unstable-variables configuration form (cddr form)))
         (bindings nil))
    (labels ((init-refinement (init eval-env)
               (multiple-value-bind (var pos neg)
                   (test-type-refinement configuration init eval-env)
                 (when (and var (or pos neg)
                            (not (member var assigned :test #'eq))
                            (not (special-variable-p configuration var)))
                   (let ((binding (env-lookup eval-env var)))
                     (when (and binding
                                (not (eq (fact-mutable (env-binding-fact binding)) :nonlinear)))
                       (list (env-binding-id binding) var pos neg))))))
             (binding-fact (name fact &optional refinement)
               (let ((specialp (special-variable-p configuration name)))
                 (when (or specialp (member name assigned) (member name nonlinear))
                   (audit-callable-transfer configuration fact 'mutable-binding))
                 (cond ((or specialp (member name nonlinear)) (make-fact :mutable :nonlinear))
                       ((member name assigned) (make-fact :type (fact-type fact) :mutable :linear))
                       (t (let ((copy (copy-immutable-fact fact)))
                            (when refinement
                              (setf (fact-refinement copy) refinement))
                            copy))))))
      (if parallelp
          (let ((evaluated
                  (loop for binding in (second form)
                        for name = (if (consp binding) (first binding) binding)
                        for init = (and (consp binding) (second binding))
                        collect (multiple-value-bind (new fact)
                                    (specialize-form configuration init environment)
                                  (list name new fact (init-refinement init environment))))))
            (let ((inner (copy-lexical-facts environment))
                  (ignorable-vars nil))
              (dolist (item evaluated)
                (destructuring-bind (name new fact refinement) item
                  (push (list name new) bindings)
                  (let ((bf (binding-fact name fact refinement)))
                    (when (downward-closure-fact-p bf) (push name ignorable-vars))
                    (env-bind inner name bf))))
              (multiple-value-bind (body fact) (specialize-body configuration (cddr form) inner)
                (when (downward-closure-fact-p fact)
                  (unsupported :configuration-indirect-call
                               "Lexical closure cannot escape its defining LET contour."))
                (env-sync-outer environment inner body-assigned)
                (values `(let ,(nreverse bindings)
                           ,@(when ignorable-vars `((declare (ignorable ,@ignorable-vars))))
                           ,@body)
                        fact))))
          (let ((inner (copy-lexical-facts environment))
                (ignorable-vars nil))
            (dolist (binding (second form))
              (let ((name (if (consp binding) (first binding) binding))
                    (init (and (consp binding) (second binding))))
                (let ((refinement (init-refinement init inner)))
                  (multiple-value-bind (new fact) (specialize-form configuration init inner)
                    (push (list name new) bindings)
                    (let ((bf (binding-fact name fact refinement)))
                      (when (downward-closure-fact-p bf) (push name ignorable-vars))
                      (env-bind inner name bf))))))
            (multiple-value-bind (body fact) (specialize-body configuration (cddr form) inner)
              (when (downward-closure-fact-p fact)
                (unsupported :configuration-indirect-call
                             "Lexical closure cannot escape its defining LET* contour."))
              (env-sync-outer environment inner assigned)
              (values `(let* ,(nreverse bindings)
                         ,@(when ignorable-vars `((declare (ignorable ,@ignorable-vars))))
                         ,@body)
                      fact)))))))

(defun strip-local-function-declarations (body local-names)
  "Remove declaration items referring to replaced local FLET/LABELS function names
so host compilers (e.g. CCL) do not reject DYNAMIC-EXTENT/INLINE/FTYPE for inlined locals."
  (multiple-value-bind (prefix exec) (body-parts body)
    (let ((cleaned nil))
      (dolist (item prefix)
        (if (and (consp item) (eq (first item) 'declare))
            (let ((specs nil))
              (dolist (spec (rest item))
                (cond
                  ((not (consp spec)) (push spec specs))
                  ((member (first spec) '(inline notinline))
                   (let ((keep (remove-if (lambda (fn) (member fn local-names :test #'equal)) (rest spec))))
                     (when keep (push (cons (first spec) keep) specs))))
                  ((eq (first spec) 'ftype)
                   (let ((keep (remove-if (lambda (fn) (member fn local-names :test #'equal)) (cddr spec))))
                     (when keep (push (list* 'ftype (second spec) keep) specs))))
                  ((member (first spec) '(dynamic-extent ignore ignorable))
                   (let ((keep (remove-if (lambda (v)
                                            (and (consp v) (eq (first v) 'function)
                                                 (member (second v) local-names :test #'equal)))
                                          (rest spec))))
                     (when keep (push (cons (first spec) keep) specs))))
                  (t (push spec specs))))
              (when specs
                (push (cons 'declare (nreverse specs)) cleaned)))
            (push item cleaned)))
      (append (nreverse cleaned) exec))))

(defun specialize-local-functions-form (configuration form environment)
  (let* ((scope (make-local-scope)) (inner (copy-lexical-facts environment))
         (locals (loop for definition in (second form)
                       collect (cons (first definition)
                                     (make-local-source :name (first definition) :definition (rest definition) :scope scope)))))
    (setf (env-functions inner) (append locals (env-functions environment)))
    (let ((fn-env (widen-linear-bindings (if (eq (first form) 'labels) inner environment))))
      (dolist (local locals)
        (setf (local-source-environment (cdr local)) fn-env)))
    (multiple-value-bind (body fact) (specialize-body configuration (cddr form) inner)
      (when (downward-closure-fact-p fact)
        (unsupported :configuration-indirect-call
                     "Lexical closure cannot escape its defining ~S contour." (first form)))
      (env-sync-outer environment inner
                      (assigned-source-variables (cons 'progn (nth-value 1 (body-parts (cddr form))))))
      (let ((cleaned-body (strip-local-function-declarations body (mapcar #'car locals))))
        (values `(labels ,(mapcar #'specialization-source (nreverse (local-scope-definitions scope)))
                   ,@cleaned-body)
                fact)))))

(defun specialize-setf-form (configuration form environment)
  (unless (evenp (length (rest form)))
    (unsupported :configuration-form "Malformed configured SETF: ~S." form))
  (let ((pairs nil) (result (literal-fact nil))
        (struct-table (unit-plan-struct-accessor-table (configuration-plan configuration))))
    (loop for (place value) on (rest form) by #'cddr
          do (unless (and (consp place)
                          (or (member (first place) *standard-native-places*)
                              (and struct-table (symbolp (first place))
                                   (gethash (first place) struct-table))))
               (unsupported :configuration-form "Unsupported configured place ~S." place))
          (multiple-value-bind (operands operand-facts) (specialize-arguments configuration (rest place) environment)
            (multiple-value-bind (new fact) (specialize-form configuration value environment)
              (audit-native-callbacks configuration (list 'setf (first place))
                                      (append operands (list new)) (append operand-facts (list fact)))
              (push (cons (first place) operands) pairs)
              (push new pairs)
              (setf result fact)
              (widen-nonlinear-in-place environment *dynamic-handler-assigned*))))
    (values `(setf ,@(nreverse pairs)) result)))

(defun specialize-multiple-value-bind-form (configuration form environment)
  ;; Let the host preserve the value count and NIL padding. Propagate exact
  ;; positional facts only when the producer explicitly yielded VALUES facts;
  ;; arbitrary native/sampled results stay conservative unknown.
  (multiple-value-bind (value fact) (specialize-form configuration (third form) environment)
    (audit-callable-transfer configuration fact 'multiple-value-bind)
    (let* ((inner (copy-lexical-facts environment))
           (body-form (cons 'progn (nth-value 1 (body-parts (cdddr form)))))
           (assigned (assigned-source-variables body-form))
           (nonlinear (nonlinear-unstable-variables configuration body-form (cdddr form)))
           (vfacts (fact-values-facts fact)))
      (loop for name in (second form)
            for idx from 0
            for pos-fact = (cond ((eq vfacts :zero) (literal-fact nil))
                                 ((consp vfacts) (or (nth idx vfacts) (literal-fact nil)))
                                 (t nil))
            for specialp = (special-variable-p configuration name)
            do (env-bind inner name
                         (cond ((or specialp (member name nonlinear))
                                (make-fact :mutable :nonlinear))
                               ((member name assigned)
                                (make-fact :type (if pos-fact (fact-type pos-fact) t)
                                           :mutable :linear))
                               (pos-fact (copy-immutable-fact pos-fact))
                               (t (make-fact)))))
      (multiple-value-bind (body result) (specialize-body configuration (cdddr form) inner)
        (when (downward-closure-fact-p result)
          (unsupported :configuration-indirect-call
                       "Lexical closure cannot escape its defining MULTIPLE-VALUE-BIND contour."))
        (env-sync-outer environment inner assigned)
        (values `(multiple-value-bind ,(second form) ,value ,@body) result)))))

(defun direct-lambda-reference-p (callee operand)
  ;; A lexical closure may be substituted only at its original direct call.
  (and (lambda-source-p callee)
       (consp operand) (eq (first operand) 'function)
       (consp (second operand)) (eq (first (second operand)) 'lambda)))

(defun specialize-multiple-value-call-form (configuration form environment)
  (multiple-value-bind (function fact) (specialize-form configuration (second form) environment)
    (multiple-value-bind (new argument-facts) (specialize-arguments configuration (cddr form) environment)
      (dolist (argument argument-facts)
        (audit-callable-transfer configuration argument 'multiple-value-call))
      (let ((callee (fact-function-designator fact)))
        (cond ((and callee (function-name-p callee)
                    (not (fact-owned-callable fact))
                    (not (gethash callee (configuration-functions configuration)))
                    (not (assoc callee *callback-arguments*)) (not (assoc callee *callback-keywords*)))
               (audit-callable-transfer configuration (make-fact :callable callee) 'multiple-value-call)
               (audit-native-callbacks configuration callee new argument-facts)
               (widen-nonlinear-in-place environment *dynamic-handler-assigned*)
               (values `(multiple-value-call (progn ,function (function ,callee)) ,@new) (make-fact)))
              ((lambda-source-p callee)
               (multiple-value-bind (lambda-form result)
                   (specialize-lambda-source configuration (lambda-source-form callee)
                                             (copy-lexical-facts (lambda-source-environment callee)))
                 (widen-nonlinear-in-place environment (call-assigned-variables callee argument-facts))
                 (values `(multiple-value-call (function ,lambda-form) ,@new) result)))
              (t (unsupported :configuration-indirect-call "Unresolved multiple-value call: ~S." form)))))))

(defun specialize-funcall-form (configuration form environment)
  (let* ((operand (second form))
         (local (and (consp operand) (eq (first operand) 'function)
                     (cdr (assoc (second operand) (env-functions environment) :test #'equal)))))
    (when local
      (return-from specialize-funcall-form
        (multiple-value-bind (arguments facts)
            (specialize-arguments configuration (cddr form) environment)
          (multiple-value-bind (call result)
              (specialize-local-call configuration local arguments facts)
            (widen-nonlinear-in-place environment (call-assigned-variables local facts))
            (values call result)))))
    (multiple-value-bind (function fact) (specialize-form configuration operand environment)
      (multiple-value-bind (arguments facts) (specialize-arguments configuration (cddr form) environment)
        (let ((callee (fact-function-designator fact)))
          (multiple-value-bind (call result)
              (cond ((and callee (function-name-p callee))
                     (specialize-known-call configuration callee arguments facts
                                            (and (fact-callable fact) environment)))
                    ((lambda-source-p callee)
                     (specialize-lambda-call configuration (rest (lambda-source-form callee)) arguments facts
                                             (copy-lexical-facts (lambda-source-environment callee))))
                    ((local-source-p callee)
                     (specialize-local-call configuration callee arguments facts))
                    (t (unsupported :configuration-indirect-call "Unresolved or escaping lexical function value.")))
            (widen-nonlinear-in-place
             environment
             (cond ((or (lambda-source-p callee) (local-source-p callee))
                    (call-assigned-variables callee facts))
                   ((and callee (function-name-p callee))
                    (call-assigned-variables
                     (and (fact-callable fact)
                          (cdr (assoc callee (env-functions environment) :test #'equal)))
                     facts))
                   (t :all)))
            ;; Preserve effects in the function operand before argument evaluation.
            (values (if (or (symbolp operand) (and (consp operand) (eq (first operand) 'function)))
                        call `(progn ,function ,call)) result)))))))

(defun test-type-refinement (configuration form environment)
  (cond
    ((and (symbolp form) (env-lookup environment form))
     (values form '(not null) 'null))
    ((not (consp form)) nil)
    ((and (member (first form) '(null not)) (= (length form) 2)
          (not (assoc (first form) (env-functions environment) :test #'equal)))
     (multiple-value-bind (var pos neg)
         (test-type-refinement configuration (second form) environment)
       (when var (values var neg pos))))
    ((and (eq (first form) 'typep) (= (length form) 3)
          (symbolp (second form)) (env-lookup environment (second form))
          (not (assoc 'typep (env-functions environment) :test #'equal))
          (consp (third form)) (eq (first (third form)) 'quote) (null (cddr (third form))))
     (let ((type (second (third form))))
       (values (second form) type `(not ,type))))
    ((and (unit-plan-record-typep-op (configuration-plan configuration))
          (eq (first form) (unit-plan-record-typep-op (configuration-plan configuration)))
          (= (length form) 3)
          (symbolp (second form)) (env-lookup environment (second form)))
     (let* ((type-arg (third form))
            (target (cond ((and (consp type-arg) (eq (first type-arg) 'quote)
                                (null (cddr type-arg)) (symbolp (second type-arg)))
                           (second type-arg))
                          ((symbolp type-arg)
                           (let ((fact (env-variable-fact environment type-arg)))
                             (when (and fact (fact-known fact) (symbolp (fact-value fact)))
                               (fact-value fact)))))))
       (when target
         (let ((matching (loop for layout in (unit-plan-layouts (configuration-plan configuration))
                               when (member target (class-description-cpl layout) :test #'eq)
                                 collect (class-description-type layout))))
           (when matching
             (let ((union (if (rest matching) (cons 'or matching) (first matching))))
               (values (second form) union `(not ,union))))))))
    ((and (symbolp (first form)) (= (length form) 2)
          (symbolp (second form)) (env-lookup environment (second form))
          (not (assoc (first form) (env-functions environment) :test #'equal)))
     (let ((layout (find (first form) (unit-plan-layouts (configuration-plan configuration))
                         :key #'class-description-predicate :test #'eq))
           (cl-pred (cdr (assoc (first form) *cl-type-predicates* :test #'eq))))
       (cond (layout
              (let ((type (class-description-type layout)))
                (values (second form) type `(not ,type))))
             (cl-pred
              (values (second form) cl-pred `(not ,cl-pred))))))
    ((and (eq (first form) 'the) (= (length form) 3))
     (test-type-refinement configuration (third form) environment))
    ((and (eq (first form) 'if)
          (or (= (length form) 3) (and (= (length form) 4) (null (fourth form)))))
     ;; (IF A B [NIL]) is (AND A B): when truthy, A was truthy.
     (multiple-value-bind (var pos neg)
         (test-type-refinement configuration (second form) environment)
       (declare (ignore neg))
       (when var (values var pos nil))))
    ((and (eq (first form) 'let) (= (length form) 3)
          (consp (second form)) (null (cdr (second form)))
          (consp (caadr form)) (= (length (caadr form)) 2)
          (symbolp (first (caadr form))))
     (let ((tmp (first (caadr form)))
           (init (second (caadr form)))
           (body (third form)))
       (cond
         ((and (symbolp init) (env-lookup environment init))
          (let ((inner (copy-lexical-facts environment)))
            (env-bind inner tmp (copy-immutable-fact (env-variable-fact environment init)))
            (multiple-value-bind (target pos neg)
                (test-type-refinement configuration body inner)
              (when (eq target tmp) (values init pos neg)))))
         ((and (consp body) (eq (first body) 'if) (= (length body) 4)
               (eq (second body) tmp) (eq (third body) tmp))
          (multiple-value-bind (v1 p1 n1) (test-type-refinement configuration init environment)
            (when (and v1 (not (eq tmp v1)))
              (multiple-value-bind (v2 p2 n2) (test-type-refinement configuration (fourth body) environment)
                (when (eq v1 v2)
                  (let ((pos (and p1 p2 (type-union p1 p2)))
                        (neg (and n1 n2 (refined-type n1 n2))))
                    (when (or pos neg)
                      (values v1 pos neg)))))))))))
    ((and (eq (first form) 'or) (rest form)
          (not (assoc 'or (env-functions environment) :test #'equal)))
     (let ((target nil) (pos-types nil) (neg-types nil) (all-pos t) (all-neg t))
       (dolist (sub (rest form)
                (when target
                  (let ((pos (when (and all-pos pos-types)
                               (reduce #'type-union (nreverse pos-types))))
                        (neg (when (and all-neg neg-types)
                               (reduce #'refined-type (nreverse neg-types)))))
                    (when (or pos neg)
                      (values target pos neg)))))
         (multiple-value-bind (var pos neg)
             (test-type-refinement configuration sub environment)
           (unless (and var (or (null target) (eq var target)))
             (return nil))
           (setf target var)
           (if pos (push pos pos-types) (setf all-pos nil))
           (if neg (push neg neg-types) (setf all-neg nil))))))))

(defun collect-test-refinements (configuration form environment)
  (cond
    ((and (symbolp form) (env-lookup environment form))
     (let* ((binding (env-lookup environment form))
            (ref (fact-refinement (env-binding-fact binding)))
            (base (list (list form '(not null) 'null))))
       (if (and ref
                (let ((target (env-lookup environment (second ref))))
                  (and target (eq (env-binding-id target) (first ref)))))
           (cons (list (second ref) (third ref) (fourth ref)) base)
           base)))
    ((and (consp form) (member (first form) '(null not)) (= (length form) 2)
          (not (assoc (first form) (env-functions environment) :test #'equal)))
     (mapcar (lambda (item) (list (first item) (third item) (second item)))
             (collect-test-refinements configuration (second form) environment)))
    (t
     (multiple-value-bind (var pos neg)
         (test-type-refinement configuration form environment)
       (when (and var (or pos neg))
         (list (list var pos neg)))))))

(defun branch-closure-assigned-variables (form environment)
  "Conservatively collect lexical variables that closures or local functions
invoked in FORM may assign. Returns a list of variable names, or :ALL when
opaque indirect calls or non-local control constructs appear."
  (let ((result *dynamic-handler-assigned*))
    (labels ((add (vars)
               (setf result (merge-assigned-vars result vars)))
             (walk-ll (ll)
               (dolist (item ll)
                 (when (and (consp item) (consp (rest item)))
                   (walk (second item)))))
             (walk (node)
               (when (eq result :all) (return-from walk))
               (cond
                 ((symbolp node)
                  (let ((fact (env-variable-fact environment node)))
                    (when fact
                      (cond ((downward-closure-fact-p fact)
                             (add (callable-assigned-variables (fact-callable fact))))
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
                      ((quote load-time-value declare) nil)
                      ((apply tagbody go catch throw unwind-protect
                        handler-bind handler-case restart-bind restart-case)
                       (setf result :all))
                      (lambda
                       (add (callable-assigned-variables
                             (make-lambda-source :form node :environment environment))))
                      ((flet labels)
                       (add (assigned-source-variables node))
                       (dolist (fn (second node))
                         (walk-ll (second fn))
                         (dolist (sub (cddr fn)) (walk sub)))
                       (dolist (sub (cddr node)) (walk sub)))
                      (function
                       (let ((target (second node)))
                         (cond ((and (consp target) (eq (first target) 'lambda))
                                (add (callable-assigned-variables
                                      (make-lambda-source :form target :environment environment))))
                               ((function-name-p target)
                                (let ((local (cdr (assoc target (env-functions environment) :test #'equal))))
                                  (when local
                                    (add (callable-assigned-variables local))))))))
                      (funcall
                       (let ((callee (second node)))
                         (cond
                           ((and (consp callee) (eq (first callee) 'function)
                                 (function-name-p (second callee)))
                            (let ((local (cdr (assoc (second callee) (env-functions environment) :test #'equal))))
                              (when local (add (callable-assigned-variables local))))
                            (dolist (sub (cddr node)) (walk sub)))
                           ((and (consp callee) (eq (first callee) 'function)
                                 (consp (second callee)) (eq (first (second callee)) 'lambda))
                            (add (callable-assigned-variables
                                  (make-lambda-source :form (second callee) :environment environment)))
                            (dolist (sub (cddr node)) (walk sub)))
                           ((symbolp callee)
                            (let ((fact (env-variable-fact environment callee)))
                              (cond ((and fact (downward-closure-fact-p fact))
                                     (add (callable-assigned-variables (fact-callable fact)))
                                     (dolist (sub (cddr node)) (walk sub)))
                                    ((and fact (fact-callable fact) (function-name-p (fact-callable fact)))
                                     (dolist (sub (cddr node)) (walk sub)))
                                    (t (setf result :all)))))
                           (t (setf result :all)))))
                      ((let let*)
                       (dolist (binding (second node))
                         (when (consp binding) (walk (second binding))))
                       (dolist (sub (cddr node)) (walk sub)))
                      ((setq setf)
                       (loop for (place val) on (rest node) by #'cddr
                             do (when (consp place) (dolist (sub (rest place)) (walk sub)))
                                (walk val)))
                      (multiple-value-bind
                       (walk (third node))
                       (dolist (sub (cdddr node)) (walk sub)))
                      ((the return-from)
                       (walk (third node)))
                      ((dotimes %dotimes)
                       (let* ((taggedp (eq head '%dotimes))
                              (spec (if taggedp (third node) (second node)))
                              (body (if taggedp (cdddr node) (cddr node))))
                         (walk (second spec))
                         (when (consp (cddr spec)) (walk (third spec)))
                         (dolist (sub (nth-value 1 (body-parts body)))
                           (unless (atom sub) (walk sub)))))
                      (block
                       (dolist (sub (cddr node)) (walk sub)))
                      (otherwise
                       (cond ((and (consp head) (eq (first head) 'lambda))
                              (add (callable-assigned-variables
                                    (make-lambda-source :form head :environment environment))))
                             ((consp head) (setf result :all))
                             ((function-name-p head)
                              (let ((local (cdr (assoc head (env-functions environment) :test #'equal))))
                                (when local (add (callable-assigned-variables local))))))
                       (dolist (sub (rest node)) (walk sub)))))))))
      (walk form))
    result))

(defun restore-nonlinear-variables (base-vars branch-vars &optional assigned-vars)
  (loop for item in branch-vars
        for base = (find (env-binding-id item) base-vars :key #'env-binding-id :test #'eq)
        collect (if (and base (eq (fact-mutable (env-binding-fact base)) :nonlinear))
                    (if (member (env-binding-name base) assigned-vars :test #'eq)
                        (let ((declared (fact-declared-type (env-binding-fact base))))
                          (make-env-binding
                           :name (env-binding-name base)
                           :id (env-binding-id base)
                           :fact (make-fact :type declared
                                            :mutable :nonlinear
                                            :declared-type declared)))
                        base)
                    item)))

(defun refine-branch-environment (configuration environment var type
                                  &key known value branch-form test-closure-assigned)
  (let* ((copy (copy-lexical-facts environment))
         (binding (env-lookup copy var))
         (old (and binding (env-binding-fact binding))))
    (when (and old
               (not (special-variable-p configuration var))
               (or (not (eq (fact-mutable old) :nonlinear))
                   (and branch-form
                        (not (var-in-assigned-p var test-closure-assigned))
                        (not (member var (assigned-source-variables branch-form) :test #'eq))
                        (not (var-in-assigned-p var (branch-closure-assigned-variables branch-form environment))))))
      (let ((new-type (refined-fact-type old type)))
        (when (and new-type (not (subtypep new-type nil)))
          (env-update copy var
                      (if (and known (null (fact-mutable old)))
                          (literal-fact value)
                          (let ((next (copy-fact old)))
                            (setf (fact-type next) new-type)
                            next))))))
    copy))

(defun form-diverges-p (form environment)
  (and (consp form)
       (case (first form)
         ((go return-from) t)
         (error (not (assoc 'error (env-functions environment) :test #'equal)))
         ((progn locally) (some (lambda (sub) (form-diverges-p sub environment)) (rest form)))
         ((let let*) (some (lambda (sub) (form-diverges-p sub environment)) (cddr form)))
         (block (and (not (source-return-p (second form) (cddr form)))
                     (some (lambda (sub) (form-diverges-p sub environment)) (cddr form))))
         (if (and (= (length form) 4)
                  (form-diverges-p (third form) environment)
                  (form-diverges-p (fourth form) environment)))
         (otherwise nil))))

(defun specialize-if-form (configuration form environment)
  (multiple-value-bind (test fact) (specialize-form configuration (second form) environment)
    (let ((test-type (fact-type fact)))
      (cond
        ((fact-known fact)
         (multiple-value-bind (body result)
             (specialize-form configuration (if (fact-value fact) (third form) (fourth form)) environment)
           (values `(progn ,test ,body) result)))
        ((and (not (subtypep test-type nil)) (subtypep test-type 'null))
         (multiple-value-bind (body result)
             (specialize-form configuration (fourth form) environment)
           (values `(progn ,test ,body) result)))
        ((and (not (eq test-type t)) (not (subtypep test-type nil))
              (subtypep `(and ,test-type null) nil))
         (multiple-value-bind (body result)
             (specialize-form configuration (third form) environment)
           (values `(progn ,test ,body) result)))
        (t
         (let* ((base-vars (env-variables environment))
                (test-assigned (assigned-source-variables (second form)))
                (test-closure-assigned (branch-closure-assigned-variables (second form) environment))
                (refinements (remove-if (lambda (item) (member (first item) test-assigned :test #'eq))
                                        (collect-test-refinements configuration (second form) environment)))
                (then-env (copy-lexical-facts environment))
                (else-env (copy-lexical-facts environment)))
           (dolist (item refinements)
             (destructuring-bind (var pos neg) item
               (when pos
                 (setf then-env (refine-branch-environment configuration then-env var pos
                                                           :known (eq pos 'null) :value nil
                                                           :branch-form (third form)
                                                           :test-closure-assigned test-closure-assigned)))
               (when neg
                 (setf else-env (refine-branch-environment configuration else-env var neg
                                                           :known (eq neg 'null) :value nil
                                                           :branch-form (fourth form)
                                                           :test-closure-assigned test-closure-assigned)))))
           (multiple-value-bind (yes left) (specialize-form configuration (third form) then-env)
             (multiple-value-bind (no right) (specialize-form configuration (fourth form) else-env)
               (let ((then-div (form-diverges-p (third form) then-env))
                     (else-div (form-diverges-p (fourth form) else-env)))
                 (cond
                   ((and else-div (not then-div))
                    (let ((then-assigned (assigned-source-variables (third form))))
                      (setf (env-variables environment)
                            (restore-nonlinear-variables base-vars (env-variables then-env) then-assigned))
                      (widen-nonlinear-in-place environment
                                                (branch-closure-assigned-variables (third form) then-env)))
                    (values `(if ,test ,yes ,no) left))
                   ((and then-div (not else-div))
                    (let ((else-assigned (assigned-source-variables (fourth form))))
                      (setf (env-variables environment)
                            (restore-nonlinear-variables base-vars (env-variables else-env) else-assigned))
                      (widen-nonlinear-in-place environment
                                                (branch-closure-assigned-variables (fourth form) else-env)))
                    (values `(if ,test ,yes ,no) right))
                   (t
                    (let ((assigned (append (assigned-source-variables (third form))
                                            (assigned-source-variables (fourth form)))))
                      (when assigned
                        (setf (env-variables environment)
                              (env-join-variables configuration base-vars
                                                  (env-variables then-env)
                                                  (env-variables else-env)
                                                  assigned)))
                      (widen-nonlinear-in-place
                       environment
                       (merge-assigned-vars
                        (branch-closure-assigned-variables (third form) then-env)
                        (branch-closure-assigned-variables (fourth form) else-env))))
                    (values `(if ,test ,yes ,no) (fact-union configuration left right)))))))))))))

(defun specialize-dotimes-form (configuration form environment)
  (let* ((taggedp (eq (first form) '%dotimes))
         (bname (if taggedp (second form) nil))
         (spec (if taggedp (third form) (second form)))
         (body (if taggedp (cdddr form) (cddr form))))
    (destructuring-bind (var count-form &optional (result-form nil result-supplied-p)) spec
      (multiple-value-bind (decls exec) (body-parts body)
        (multiple-value-bind (count-src count-fact)
            (specialize-form configuration count-form environment)
          (let* ((var-special-p (or (special-variable-p configuration var)
                                    (not (null (member var (declared-special-variables decls) :test #'eq)))))
                 (has-tags-p (some #'atom exec))
                 (var-assigned-p (some (lambda (item)
                                         (and (consp item)
                                              (member var (assigned-source-variables item) :test #'eq)))
                                       exec))
                 (unroll-n (when (and (fact-known count-fact)
                                      (integerp (fact-value count-fact)))
                             (max 0 (fact-value count-fact))))
                 (can-unroll-p (and unroll-n
                                    (<= unroll-n 16)
                                    (not var-special-p)
                                    (not has-tags-p)
                                    (not var-assigned-p)
                                    (<= (* (max 1 unroll-n) (form-node-count exec 300)) 2000)))
                 (cell (cons bname nil))
                 (*block-return-facts* (cons cell *block-return-facts*)))
            (cond
              (can-unroll-p
               (let ((steps nil)
                     (diverged nil))
                 (dotimes (k unroll-n)
                   (let ((step-env (copy-lexical-facts environment)))
                     (env-bind step-env var (literal-fact k))
                     (multiple-value-bind (step-body step-fact)
                         (specialize-body configuration (append decls exec) step-env)
                       (declare (ignore step-fact))
                       (env-sync-outer environment step-env
                                       (assigned-source-variables (cons 'progn exec)))
                       (push `(let ((,var ,k))
                                (declare (ignorable ,var))
                                ,@step-body)
                             steps)
                       (when (some (lambda (sub) (form-diverges-p sub step-env)) exec)
                         (setf diverged t)
                         (return)))))
                 (let ((res-env (copy-lexical-facts environment)))
                   (env-bind res-env var (literal-fact unroll-n))
                   (multiple-value-bind (res-src res-fact)
                       (cond (diverged (values nil (make-fact)))
                             ((not result-supplied-p) (values nil (literal-fact nil)))
                             (t (specialize-form configuration result-form res-env)))
                     (let* ((returned (cdr cell))
                            (final-fact
                              (cond ((null returned) res-fact)
                                    (diverged
                                     (reduce (lambda (a b) (fact-union configuration a b))
                                             (rest returned) :initial-value (first returned)))
                                    (t (reduce (lambda (a b) (fact-union configuration a b))
                                               returned :initial-value res-fact))))
                            (body-forms
                              (append (list count-src)
                                      (nreverse steps)
                                      (unless diverged
                                        (list (if (not result-supplied-p)
                                                  nil
                                                  `(let ((,var ,unroll-n))
                                                     (declare (ignorable ,var))
                                                     ,res-src)))))))
                       (values (if (or returned
                                       (some (lambda (sub) (source-return-p bname sub)) exec)
                                       (and result-supplied-p (source-return-p bname result-form)))
                                   `(block ,bname ,@body-forms)
                                   `(progn ,@body-forms))
                               final-fact))))))
              (t
               (let* ((lim (gensym "LIMIT"))
                      (loop-tag (gensym "LOOP"))
                      (end-tag (gensym "END"))
                      (loop-env (widen-linear-bindings environment))
                      (special-decls
                        (loop for d in decls
                              for specs = (remove-if-not (lambda (s) (and (consp s) (eq (first s) 'special))) (rest d))
                              when specs collect (cons 'declare specs))))
                 (env-bind loop-env var
                           (make-fact :type (if (and (not var-special-p)
                                                     (subtypep (fact-type count-fact) 'fixnum))
                                                'fixnum
                                                'integer)
                                      :mutable :nonlinear))
                 (let* ((walked-body
                          (if has-tags-p
                              (let ((tag-env (copy-lexical-facts loop-env)))
                                (append decls
                                        (mapcar (lambda (item)
                                                  (if (atom item)
                                                      (progn (setf tag-env (copy-lexical-facts loop-env)) item)
                                                      (specialize-form configuration item tag-env)))
                                                exec)))
                              (specialize-body configuration (append decls exec) (copy-lexical-facts loop-env))))
                        (res-env (copy-lexical-facts loop-env)))
                   (multiple-value-bind (res-src res-fact)
                       (if result-supplied-p
                           (specialize-form configuration result-form res-env)
                           (values nil (literal-fact nil)))
                     (let* ((returned (cdr cell))
                            (final-fact
                              (if (null returned)
                                  res-fact
                                  (reduce (lambda (a b) (fact-union configuration a b))
                                          returned :initial-value res-fact))))
                       (if (not taggedp)
                           (values `(dotimes (,var ,count-src ,@(when result-supplied-p (list res-src)))
                                      ,@walked-body)
                                   final-fact)
                           (multiple-value-bind (out-decls out-exec) (body-parts walked-body)
                             (values `(block ,bname
                                        (let ((,lim ,count-src)
                                              (,var 0))
                                          ,@out-decls
                                          (declare (ignorable ,var))
                                          (tagbody
                                             ,loop-tag
                                             (when (>= ,var ,lim) (go ,end-tag))
                                             ,@out-exec
                                             (setq ,var (1+ ,var))
                                             (go ,loop-tag)
                                             ,end-tag)
                                          ,@(if (not result-supplied-p)
                                                '(nil)
                                                (if special-decls
                                                    `((locally ,@special-decls ,res-src))
                                                    `(,res-src)))))
                                     final-fact)))))))))))))))

(defun specialize-form (configuration form environment)
  (when (atom form)
    (return-from specialize-form
      (values form (if (symbolp form)
                       (or (env-variable-fact environment form)
                           (and (constantp form) (literal-fact (symbol-value form))) (make-fact))
                       (literal-fact form)))))
  (case (first form)
    (quote (values form (literal-fact (second form))))
    (function (specialize-function-reference-form configuration form environment))
    (the
     (multiple-value-bind (new fact) (specialize-form configuration (third form) environment)
       (let ((result (copy-fact fact))
             (primary (primary-values-type (second form))))
         (setf (fact-type result) (refined-fact-type result primary))
         (values `(the ,(second form) ,new) result))))
    ;; Only generated captures reach this traversal; authored load-time code is refused earlier.
    (load-time-value (values form (make-fact)))
    ((let let*) (specialize-let-form configuration form environment))
    ((flet labels) (specialize-local-functions-form configuration form environment))
    (if (specialize-if-form configuration form environment))
    (setq
     (let ((forms nil) (result (literal-fact nil)))
       (loop for (name value) on (rest form) by #'cddr
             do (multiple-value-bind (new fact) (specialize-form configuration value environment)
                  (audit-callable-transfer configuration fact 'setq)
                  (let ((old (env-variable-fact environment name)))
                    (when (and old
                               (or (eq (fact-mutable old) :linear)
                                   (and (eq (fact-mutable old) :nonlinear)
                                        (not (special-variable-p configuration name)))))
                      (let ((declared (fact-declared-type old)))
                        (env-update environment name
                                    (make-fact :type (refined-type (fact-type fact) declared)
                                               :owned-callable (fact-owned-callable fact)
                                               :mutable (fact-mutable old)
                                               :declared-type declared)))))
                  (push `(setq ,name ,new) forms) (setf result fact)))
       (values `(progn ,@(nreverse forms)) result)))
    (setf (specialize-setf-form configuration form environment))
    ((progn locally)
     (multiple-value-bind (body fact) (specialize-body configuration (rest form) environment)
       (values (cons (first form) body) fact)))
    ((dotimes %dotimes)
     (multiple-value-bind (res fact) (specialize-dotimes-form configuration form environment)
       (widen-nonlinear-in-place environment)
       (values res fact)))
    (block
     (let* ((bname (second form))
            (cell (cons bname nil))
            (*block-return-facts* (cons cell *block-return-facts*)))
       (multiple-value-bind (body fact) (specialize-body configuration (cddr form) environment)
         (when (source-return-p bname (cddr form))
           (widen-nonlinear-in-place environment))
         (let* ((returned (cdr cell))
                (fallthrough-div (some (lambda (sub) (form-diverges-p sub environment))
                                       (nth-value 1 (body-parts (cddr form)))))
                (result
                  (if (null returned)
                      fact
                      (let ((acc (if fallthrough-div (first returned) fact)))
                        (dolist (rf (if fallthrough-div (rest returned) returned) acc)
                          (setf acc (fact-union configuration acc rf)))))))
           (values `(block ,bname ,@body) result)))))
    (return-from
     (multiple-value-bind (new fact) (specialize-form configuration (third form) environment)
       (audit-callable-transfer configuration fact 'return-from)
       (let ((cell (assoc (second form) *block-return-facts* :test #'eq)))
         (when cell (push fact (cdr cell))))
       (values `(return-from ,(second form) ,new) fact)))
    (catch
     (multiple-value-bind (tag tag-fact) (specialize-form configuration (second form) environment)
       (audit-callable-transfer configuration tag-fact 'catch)
       (multiple-value-bind (body fact)
           (specialize-body configuration (cddr form) (widen-nonlinear-bindings environment))
         (widen-nonlinear-in-place environment)
         (values `(catch ,tag ,@body) (make-fact :owned-callable (fact-owned-callable fact))))))
    (throw
     (multiple-value-bind (tag tag-fact) (specialize-form configuration (second form) environment)
       (audit-callable-transfer configuration tag-fact 'throw)
       (multiple-value-bind (val val-fact) (specialize-form configuration (third form) environment)
         (audit-callable-transfer configuration val-fact 'throw)
         (values `(throw ,tag ,val) (make-fact)))))
    (go (values form (make-fact)))
    (tagbody
     (let* ((entry-env (widen-nonlinear-bindings environment))
            (block-env (copy-lexical-facts environment))
            (forms (mapcar (lambda (node)
                             (if (atom node)
                                 (progn (setf block-env (copy-lexical-facts entry-env)) node)
                                 (specialize-form configuration node block-env)))
                           (rest form))))
       (widen-nonlinear-in-place environment)
       (values `(tagbody ,@forms) (literal-fact nil))))
    (unwind-protect
     (multiple-value-bind (new fact)
         (specialize-form configuration (second form) (widen-nonlinear-bindings environment))
       (widen-nonlinear-in-place environment)
       (values `(unwind-protect ,new
                  ,@(mapcar (lambda (node) (specialize-form configuration node environment))
                            (cddr form)))
               fact)))
    (multiple-value-prog1
     (multiple-value-bind (new fact) (specialize-form configuration (second form) environment)
       (values `(multiple-value-prog1 ,new
                  ,@(mapcar (lambda (node) (specialize-form configuration node environment))
                            (cddr form)))
               fact)))
    (assert
     (when (third form)
       (unsupported :configuration-form "Configured ASSERT places need restart-store realization."))
     (let ((test (specialize-form configuration (second form) environment)))
       (multiple-value-bind (data facts) (specialize-arguments configuration (cdddr form) environment)
         (audit-native-callbacks configuration 'assert data facts)
         (widen-nonlinear-in-place environment *dynamic-handler-assigned*)
         (values `(assert ,test nil ,@data) (literal-fact nil)))))
    (check-type
     (let ((place (specialize-form configuration (second form) environment)))
       ;; CHECK-TYPE may signal TYPE-ERROR with a STORE-VALUE restart mutating PLACE
       ;; and/or invoking active dynamic handlers.
       (when (symbolp (second form))
         (let ((old (env-variable-fact environment (second form))))
           (when (and old (member (fact-mutable old) '(:linear :nonlinear) :test #'eq))
             (let ((declared (fact-declared-type old)))
               (env-update environment (second form)
                           (make-fact :type declared
                                      :mutable (fact-mutable old)
                                      :declared-type declared))))))
       (widen-nonlinear-in-place environment *dynamic-handler-assigned*)
       (values `(check-type ,place ,(third form) ,@(cdddr form)) (literal-fact nil))))
    (handler-case
     (let ((safe-env (widen-nonlinear-bindings environment)))
       (multiple-value-bind (expr expr-fact)
           (specialize-form configuration (second form) (copy-lexical-facts safe-env))
         (let ((result-fact expr-fact) (clauses nil))
           (dolist (clause (cddr form))
             (destructuring-bind (type lambda-list &rest body) clause
               (multiple-value-bind (new-ll inner)
                   (specialize-clause-lambda-list configuration lambda-list (copy-lexical-facts safe-env)
                                                  :default-type (if (eq type :no-error) t type))
                 (multiple-value-bind (new-body clause-fact)
                     (specialize-body configuration body inner)
                   (setf result-fact (fact-union configuration result-fact clause-fact))
                   (push `(,type ,new-ll ,@new-body) clauses)))))
           (widen-nonlinear-in-place environment)
           (values `(handler-case ,expr ,@(nreverse clauses)) result-fact)))))
    ((handler-bind restart-bind)
     (let* ((handler-assigned nil)
            (bindings
             (loop for (name fn . options) in (second form)
                   collect
                   (let ((new-fn
                           (cond ((and (consp fn) (eq (first fn) 'function)
                                       (consp (second fn)) (eq (first (second fn)) 'lambda))
                                  (setf handler-assigned
                                        (merge-assigned-vars
                                         handler-assigned
                                         (callable-assigned-variables
                                          (make-lambda-source :form (second fn) :environment environment))))
                                  (list 'function (specialize-lambda-source configuration (second fn)
                                                                            (widen-nonlinear-bindings environment))))
                                 ((and (consp fn) (eq (first fn) 'lambda))
                                  (setf handler-assigned
                                        (merge-assigned-vars
                                         handler-assigned
                                         (callable-assigned-variables
                                          (make-lambda-source :form fn :environment environment))))
                                  (list 'function (specialize-lambda-source configuration fn
                                                                            (widen-nonlinear-bindings environment))))
                                 (t (multiple-value-bind (s f) (specialize-form configuration fn environment)
                                      (audit-callable-transfer configuration f (first form))
                                      (setf handler-assigned
                                            (merge-assigned-vars
                                             handler-assigned
                                             (if (downward-closure-fact-p f)
                                                 (callable-assigned-variables (fact-callable f))
                                                 :all)))
                                      s)))))
                     `(,name ,new-fn
                             ,@(loop for (key val) on options by #'cddr
                                     append
                                     (let ((new-opt
                                             (cond ((and (consp val) (eq (first val) 'function)
                                                         (consp (second val)) (eq (first (second val)) 'lambda))
                                                    (setf handler-assigned
                                                          (merge-assigned-vars
                                                           handler-assigned
                                                           (callable-assigned-variables
                                                            (make-lambda-source :form (second val) :environment environment))))
                                                    (list 'function (specialize-lambda-source configuration (second val)
                                                                                              (widen-nonlinear-bindings environment))))
                                                   ((and (consp val) (eq (first val) 'lambda))
                                                    (setf handler-assigned
                                                          (merge-assigned-vars
                                                           handler-assigned
                                                           (callable-assigned-variables
                                                            (make-lambda-source :form val :environment environment))))
                                                    (list 'function (specialize-lambda-source configuration val
                                                                                              (widen-nonlinear-bindings environment))))
                                                   (t (multiple-value-bind (sv sf) (specialize-form configuration val environment)
                                                        (when (member key '(:test-function :interactive-function :report-function))
                                                          (setf handler-assigned
                                                                (merge-assigned-vars
                                                                 handler-assigned
                                                                 (if (downward-closure-fact-p sf)
                                                                     (callable-assigned-variables (fact-callable sf))
                                                                     :all))))
                                                        sv)))))
                                       (list key new-opt))))))))
       (multiple-value-bind (body fact)
           (let ((*dynamic-handler-assigned*
                   (merge-assigned-vars *dynamic-handler-assigned* handler-assigned)))
             (specialize-body configuration (cddr form) (widen-nonlinear-bindings environment)))
         (widen-nonlinear-in-place environment)
         (values `(,(first form) ,bindings ,@body) fact))))
    (restart-case
     (let ((safe-env (widen-nonlinear-bindings environment))
           (option-assigned nil))
       ;; Collect variables assigned inside :test/:interactive/:report option lambdas
       ;; before specializing the restartable form, since FIND-RESTART / INVOKE-RESTART
       ;; can run those lambdas dynamically while evaluating (second form).
       (dolist (clause (cddr form))
         (let ((rest-clause (cddr clause)))
           (loop while (keywordp (first rest-clause))
                 do (let ((key (pop rest-clause)) (val (pop rest-clause)))
                      (when (member key '(:test :interactive :report))
                        (setf option-assigned
                              (merge-assigned-vars
                               option-assigned
                               (cond ((and (consp val) (eq (first val) 'lambda))
                                      (callable-assigned-variables
                                       (make-lambda-source :form val :environment safe-env)))
                                     ((and (consp val) (eq (first val) 'function)
                                           (consp (second val)) (eq (first (second val)) 'lambda))
                                      (callable-assigned-variables
                                       (make-lambda-source :form (second val) :environment safe-env)))
                                     ((or (stringp val) (symbolp val)) nil)
                                     (t :all)))))))))
       (multiple-value-bind (expr expr-fact)
           (let ((*dynamic-handler-assigned*
                   (merge-assigned-vars *dynamic-handler-assigned* option-assigned)))
             (specialize-form configuration (second form) (copy-lexical-facts safe-env)))
         (let ((result-fact expr-fact) (clauses nil))
           (dolist (clause (cddr form))
             (destructuring-bind (name lambda-list &rest rest-clause) clause
               (let ((options nil) (body rest-clause))
                 (loop while (keywordp (first body))
                       do (let ((key (pop body)) (val (pop body)))
                            (push key options)
                            (push (cond ((and (consp val) (eq (first val) 'lambda))
                                         (specialize-lambda-source configuration val safe-env))
                                        ((or (stringp val) (symbolp val)) val)
                                        (t (specialize-form configuration val safe-env)))
                                  options)))
                 (multiple-value-bind (new-ll inner)
                     (specialize-clause-lambda-list configuration lambda-list (copy-lexical-facts safe-env))
                   (multiple-value-bind (new-body clause-fact)
                       (specialize-body configuration body inner)
                     (setf result-fact (fact-union configuration result-fact clause-fact))
                     (push `(,name ,new-ll ,@(nreverse options) ,@new-body) clauses))))))
           (widen-nonlinear-in-place environment)
           (values `(restart-case ,expr ,@(nreverse clauses)) result-fact)))))
    (lambda (specialize-function-reference-form configuration (list 'function form) environment))
    (multiple-value-bind (specialize-multiple-value-bind-form configuration form environment))
    (multiple-value-call (specialize-multiple-value-call-form configuration form environment))
    (funcall (specialize-funcall-form configuration form environment))
    (otherwise
     (cond ((and (symbolp (first form))
                 (eq (first form) (unit-plan-direct-call-op (configuration-plan configuration))))
            (let ((target (second (second form))))
              (specialize-known-call configuration target *direct-forward-args* *direct-forward-facts* environment)))
           ((and (symbolp (first form)) (special-operator-p (first form)))
            (unsupported :configuration-form "Unsupported configured special form ~S." (first form)))
           ((and (consp (first form)) (eq (caar form) 'lambda))
            (multiple-value-bind (arguments facts) (specialize-arguments configuration (rest form) environment)
              (specialize-lambda-call configuration (rest (first form)) arguments facts environment)))
           ((and (symbolp (first form)) (macro-function (first form))
                 (not (assoc (first form) (env-functions environment) :test #'equal)))
            (unsupported :configuration-form "Unexpanded configured macro ~S." form))
           (t (multiple-value-bind (arguments facts) (specialize-arguments configuration (rest form) environment)
                (multiple-value-bind (call result)
                    (specialize-known-call configuration (first form) arguments facts environment)
                  (let ((local (cdr (assoc (first form) (env-functions environment) :test #'equal))))
                    (widen-nonlinear-in-place environment (call-assigned-variables local facts)))
                  (values call result))))))))
