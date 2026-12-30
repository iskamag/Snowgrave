(in-package #:snowgrave)

;;; A configured entry owns one cold-validated component graph. Only declared
;;; role edges are sealed; ordinary values, arrays and collection state remain
;;; mutable. Source specialization selects EMFs and physical slots from declared
;;; roles and lexical facts. An unresolved selector is rejected before compilation.

(defstruct configuration
  unit roles fields inferred-roles inferred-fields entry write-fields emitted functions
  (vector-roles (make-hash-table :test #'eq))
  (specializations (make-hash-table :test #'equal))
  (mutations (make-hash-table :test #'eq))
  (captures (make-array 0 :adjustable t :fill-pointer 0))
  (identities (make-hash-table :test #'eq)))
(defvar *configuration-sequence* 0)
(defvar *configuration* nil)

(defun portable-value-type (value)
  (cond ((null value) 'null)
        ((eq value t) '(eql t))
        ((numberp value) (type-of value))
        ((arrayp value)
         (let* ((elem (array-element-type value))
                (fixed-p (and (typep value 'simple-array)
                              (not (adjustable-array-p value))
                              (not (array-has-fill-pointer-p value))))
                (dims (if fixed-p
                          (array-dimensions value)
                          (make-list (array-rank value) :initial-element '*))))
           (if fixed-p
               `(simple-array ,elem ,dims)
               `(array ,elem ,dims))))
        (t (class-name (class-of value)))))

(defun generalized-role-type (value)
  (cond ((null value) 'null)
        ((arrayp value)
         (let* ((elem (array-element-type value))
                (dims (make-list (array-rank value) :initial-element '*))
                (simple-p (and (typep value 'simple-array)
                               (not (adjustable-array-p value))
                               (not (array-has-fill-pointer-p value)))))
           (if simple-p
               `(simple-array ,elem ,dims)
               `(array ,elem ,dims))))
        (t (type-of value))))

(defun configured-value (configuration value)
  ;; Borrow a live value without treating it as a quoted immutable literal.
  ;; COMPILE evaluates LOAD-TIME-VALUE now; no compiler environment is retained
  ;; by the result. The object's class is stable, while its data stays mutable.
  (let ((index (vector-push-extend value (configuration-captures configuration)))
        (type (portable-value-type value)))
    `(the ,type
       (load-time-value (aref (configuration-captures *configuration*) ,index) nil))))

(defun configuration-layout (unit object)
  (when (typep object 'structure-object)
    (find (type-of object) (unit-plan-layouts (closed-unit-plan unit))
          :key #'class-description-type)))

(defun configuration-slot (layout name)
  (or (find name (class-description-slots layout) :key #'slot-description-name)
      (unsupported :configuration-slot "~S has no slot ~S." (class-description-name layout) name)))

(defun validate-role-declarations (unit declarations)
  (dolist (declaration declarations)
    (let ((layout (find (first declaration) (unit-plan-layouts (closed-unit-plan unit))
                        :key #'class-description-name)))
      (unless layout
        (unsupported :configuration-class "Unknown role class ~S." (first declaration)))
      (dolist (group (rest declaration))
        (dolist (slot (if (symbolp group) (list group) group))
          (configuration-slot layout slot))))))

(defun component-vector-p (unit value)
  (and (simple-vector-p value)
       (loop for elem across value
             always (or (null elem) (configuration-layout unit elem)))))

(defun configuration-role-values (unit layout object slots)
  (declare (ignore layout))
  (mapcar (lambda (slot)
            (let ((bound-acc (slot-description-bound-accessor slot)))
              (when bound-acc
                (unless (logbitp (slot-description-bound-bit slot) (funcall bound-acc object))
                  (unsupported :unbound-role "Configuration role ~S is unbound." (slot-description-name slot)))))
            (let ((value (funcall (slot-description-field slot) object)))
              (unless (or (null value)
                          (configuration-layout unit value)
                          (component-vector-p unit value))
                (unsupported :configuration-role
                             "Role ~S needs an owned component, component vector, or NIL, got ~S."
                             (slot-description-name slot) (type-of value)))
              value))
          slots))

(defun register-role-group (configuration layout object group)
  (let* ((names (if (symbolp group) (list group) group))
         (slots (mapcar (lambda (name) (configuration-slot layout name)) names))
         (values (configuration-role-values (configuration-unit configuration) layout object slots))
         (allowed (remove-duplicates values))
         (roles (configuration-roles configuration))
         (fields (configuration-fields configuration)))
    (unless (= (length names) (length (remove-duplicates names)))
      (unsupported :configuration-role "Repeated role in group ~S." group))
    (dolist (slot slots)
      (let ((existing (assoc (slot-description-name slot) (gethash object roles))))
        (if existing
            (unless (and (= (length (cdr existing)) (length allowed))
                         (every (lambda (v) (member v (cdr existing) :test #'eq)) allowed))
              (unsupported :configuration-role "Conflicting repeated role ~S." (slot-description-name slot)))
            (progn
              (push (cons (slot-description-name slot) allowed) (gethash object roles))
              (push (cons object allowed) (gethash (slot-description-field slot) fields))))))
    (dolist (val values)
      (when (and (simple-vector-p val) (plusp (length val)))
        (let ((types (remove-duplicates
                      (loop for elem across val
                            collect (if (null elem) 'null (type-of elem))))))
          (setf (gethash val (configuration-vector-roles configuration)) types))))
    values))

(defun auto-inferrable-role-value-p (unit value)
  (or (null value)
      (configuration-layout unit value)
      (and (arrayp value) (not (simple-vector-p value)) (not (stringp value)))))

(defun prepare-configuration (unit roots declarations)
  (validate-role-declarations unit declarations)
  (let ((configuration (make-configuration
                        :unit unit
                        :roles (make-hash-table :test #'eq)
                        :fields (make-hash-table :test #'eq)
                        :inferred-roles (make-hash-table :test #'eq)
                        :inferred-fields (make-hash-table :test #'eq)))
        (seen (make-hash-table :test #'eq)))
    (labels ((visit-value (val)
               (if (simple-vector-p val)
                   (loop for elem across val do (visit elem))
                   (visit val)))
             (infer-immutable-slots (layout object)
               (let ((explicit (gethash object (configuration-roles configuration)))
                     (inferred-roles (configuration-inferred-roles configuration))
                     (inferred-fields (configuration-inferred-fields configuration)))
                 (dolist (slot (class-description-slots layout))
                   (let ((sname (slot-description-name slot)))
                     (when (and (slot-description-immutable-p slot)
                                (not (assoc sname explicit)))
                       (let ((bound-acc (slot-description-bound-accessor slot)))
                         (when (or (null bound-acc)
                                   (logbitp (slot-description-bound-bit slot)
                                            (funcall bound-acc object)))
                           (let ((val (funcall (slot-description-field slot) object)))
                             (cond
                               ((auto-inferrable-role-value-p unit val)
                                (let ((allowed (list val)))
                                  (push (cons sname allowed) (gethash object inferred-roles))
                                  (push (cons object allowed)
                                        (gethash (slot-description-field slot) inferred-fields)))
                                (when (configuration-layout unit val)
                                  (visit-value val)))
                               ((and (simple-vector-p val) (component-vector-p unit val))
                                ;; Traverse component vectors to infer immutable slots on
                                ;; reachable components, without sealing mutable vector contents.
                                (visit-value val)))))))))))
             (visit (object)
               (let ((layout (configuration-layout unit object)))
                 (when (and layout (not (gethash object seen)))
                   (setf (gethash object seen) t)
                   (dolist (declaration declarations)
                     (when (member (first declaration) (class-description-cpl layout))
                       (dolist (group (rest declaration))
                         (dolist (val (register-role-group configuration layout object group))
                           (visit-value val)))))
                   (infer-immutable-slots layout object)))))
      (mapc #'visit roots))
    configuration))

(defun check-configuration-arguments (unit entry arguments)
  (let* ((row (assoc entry (unit-plan-entries (closed-unit-plan unit)) :test #'equal))
         (domains (second row))
         (variable-arity-p (third row)))
    (unless (if variable-arity-p
                (>= (length arguments) (length domains))
                (= (length domains) (length arguments)))
      (unsupported :configuration-arguments
                   "Entry ~S expects ~:[~D~;at least ~D~] arguments."
                   entry variable-arity-p (length domains)))
    (loop for argument in arguments for domain in domains
          unless (typep argument domain)
            do (unsupported :configuration-arguments "Argument for ~S does not satisfy ~S." entry domain))))

(defun same-configuration-roles-p (left right)
  "Compare frozen role facts without depending on traversal or group order."
  (and (= (hash-table-count left) (hash-table-count right))
       (loop for owner being the hash-keys of left using (hash-value slots)
             always
             (multiple-value-bind (other presentp) (gethash owner right)
               (and presentp (= (length slots) (length other))
                    (every (lambda (slot)
                             (let ((match (assoc (car slot) other)))
                               (and match (= (length (cdr slot)) (length (cdr match)))
                                    (every (lambda (value) (member value (cdr match) :test #'eq))
                                           (cdr slot)))))
                           slots))))))

(defun configuration-role-guard (configuration rows object
                                 &key (operation :read) value (require-owner t))
  `(cond ,@(loop for (owner . allowed) in rows
                 collect `((eq ,object ,(configured-value configuration owner))
                           ,(case operation
                              (:write
                               `(unless (member ,value ,(configured-value configuration allowed) :test #'eq)
                                  (error "Cannot reconfigure a bound component role.")))
                              (:unbind `(error "Cannot unbind a sealed component role.")))))
         ,@(when require-owner '((t (error "Object is outside the bound component graph."))))))

(defun index-configuration-write-seals (unit registry)
  "Index a cold seal snapshot by physical field, without changing read facts."
  (let ((fields (make-hash-table :test #'eq)))
    (maphash
     (lambda (owner slots)
       (let ((layout (configuration-layout unit owner)))
         (dolist (slot slots)
           (push (cons owner (cdr slot))
                 (gethash (slot-description-field (configuration-slot layout (car slot))) fields)))))
     registry)
    fields))

(defun role-type-check-form (configuration value-sym types)
  (let* ((layouts (unit-plan-layouts (configuration-plan configuration)))
         (checks (loop for type in types
                       for layout = (find type layouts :key #'class-description-type :test #'eq)
                       collect (cond ((eq type 'null) `(null ,value-sym))
                                     (layout `(,(class-description-predicate layout) ,value-sym))
                                     (t `(typep ,value-sym ',type))))))
    (if (null (rest checks)) (first checks) `(or ,@checks))))

(defun configured-slot-body (configuration plan row roles role-mode &optional receiver knownp bound-proven-p)
  (let* ((field (slot-case-field row)) (body (slot-case-body row))
         (object (slot-plan-object plan)) (value (slot-plan-value plan))
         (values (remove-duplicates (loop for r in roles append (copy-list (cdr r)))))
         (types (remove-duplicates (mapcar #'generalized-role-type values) :test #'equal)))
    (cond
      ((null roles)
       (let* ((rows (gethash field (configuration-write-fields configuration)))
              (seals (if knownp (remove-if-not (lambda (r) (eq (car r) receiver)) rows) rows)))
         (cond ((and seals (member (slot-plan-operation plan) '(:write :unbind)))
                `(progn ,(configuration-role-guard configuration seals object
                           :operation (slot-plan-operation plan) :value value :require-owner nil)
                        ,body))
               ((and bound-proven-p (eq (slot-plan-operation plan) :read))
                (let ((declared (slot-case-declared-type row)))
                  (if (eq declared t)
                      `(,field ,object)
                      `(the ,declared (,field ,object)))))
               (t body))))
      ((eq role-mode :inferred-vector)
       (let ((result-type (if (null (rest types)) (first types) `(or ,@types)))
             (val (gensym "ROLE-VAL")))
         `(let ((,val ,body))
            (unless ,(role-type-check-form configuration val types)
              (error "Role value is outside sealed component types."))
            (the ,result-type ,val))))
      (t
       (ecase (slot-plan-operation plan)
         (:read (if (= (length values) 1)
                    `(progn ,(configuration-role-guard configuration roles object)
                            ,(if (null (first values)) nil (configured-value configuration (first values))))
                    (let ((result-type (if (null (rest types)) (first types) `(or ,@types))))
                      (if (= (length roles) 1)
                          `(progn ,(configuration-role-guard configuration roles object)
                                  (the ,result-type ,body))
                          (let ((val (gensym "ROLE-VAL")))
                            `(progn
                               ,(configuration-role-guard configuration roles object)
                               (let ((,val ,body))
                                 (unless ,(role-type-check-form configuration val types)
                                   (error "Role value is outside sealed component types."))
                                 (the ,result-type ,val))))))))
         (:boundp `(progn ,(configuration-role-guard configuration roles object) t))
         (:unbind `(error "Cannot unbind a sealed component role."))
         (:write `(progn ,(configuration-role-guard configuration roles object
                           :operation :write :value value) ,body)))))))

(defun check-configuration-seals (configuration)
  (let ((previous (closed-unit-seals (configuration-unit configuration))))
    (maphash
     (lambda (object slots)
       (dolist (slot slots)
         (let ((old (assoc (car slot) (gethash object previous))))
           (when (and old (or (set-difference (cdr slot) (cdr old)) (set-difference (cdr old) (cdr slot))))
             (unsupported :configuration-seal "Binding would change an existing role seal for ~S." (car slot))))))
     (configuration-roles configuration))))

(defun merged-configuration-seals (configuration)
  (let ((registry (make-hash-table :test #'eq)) (changed (make-hash-table :test #'eq))
        (unit (configuration-unit configuration)))
    (maphash (lambda (object slots) (setf (gethash object registry) (copy-list slots)))
             (closed-unit-seals (configuration-unit configuration)))
    (maphash (lambda (object slots)
               (dolist (slot slots)
                 (unless (assoc (car slot) (gethash object registry))
                   (push slot (gethash object registry))
                   (pushnew object
                            (gethash (slot-description-field
                                      (configuration-slot (configuration-layout unit object) (car slot)))
                                     changed) :test #'eq))))
             (configuration-roles configuration))
    (values registry changed)))

(defun compile-sealed-writer (configuration plan registry)
  (let* ((unit (configuration-unit configuration))
         (name (slot-plan-name plan))
         (object (slot-plan-object plan))
         (value (slot-plan-value plan))
         (rows (loop for owner being the hash-keys of registry using (hash-value slots)
                     for slot = (assoc (slot-plan-slot plan) slots)
                     when slot collect (cons owner (cdr slot)))))
    (when rows
      (let* ((original (or (gethash name (closed-unit-sealed-writers unit)) (fdefinition name)))
             (source
               `(lambda ,(slot-plan-arguments plan)
                  ,(configuration-role-guard configuration rows object
                     :operation (slot-plan-operation plan) :value value :require-owner nil)
                  (funcall ,(configured-value configuration original) ,@(slot-plan-arguments plan)))))
        (list name original (compile-function nil source :configuration-seal))))))
