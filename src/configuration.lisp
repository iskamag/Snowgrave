(in-package #:snowgrave)

;;; A configured entry owns one cold-validated component graph. Only declared
;;; role edges are sealed; ordinary values, arrays and collection state remain
;;; mutable. Source specialization selects EMFs and physical slots from declared
;;; roles and lexical facts. An unresolved selector is rejected before compilation.

(defstruct (runtime-arg (:constructor runtime-arg (type)))
  "Placeholder for a runtime-supplied parameter in SNOWGRAVE:BIND-ENTRY."
  type)

(defstruct configuration
  unit roles fields inferred-roles inferred-fields entry write-fields emitted functions
  (vector-roles (make-hash-table :test #'eq))
  (inferred-vector-types (make-hash-table :test #'eq))
  (inferred-mutable-types (make-hash-table :test #'eq))
  (inferred-vector-slot-types (make-hash-table :test #'eq))
  (reachable-classes nil)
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

(defun resolve-runtime-arg-type (unit type)
  "Resolve source class names inside TYPE to UNIT's closed record types (including all subclasses)."
  (let ((layouts (unit-plan-layouts (closed-unit-plan unit))))
    (labels ((resolve (ty)
               (cond
                 ((symbolp ty)
                  (let ((subclasses (loop for l in layouts
                                          when (member ty (class-description-cpl l) :test #'eq)
                                            collect (class-description-type l))))
                    (cond ((null subclasses) ty)
                          ((null (rest subclasses)) (first subclasses))
                          (t (cons 'or subclasses)))))
                 ((and (consp ty) (member (first ty) '(or and not)))
                  (cons (first ty) (mapcar #'resolve (rest ty))))
                 (t ty))))
      (resolve type))))

(defun lower-value (unit value &key (memo (make-hash-table :test #'eq)))
  "Lower a live host CLOS object graph into UNIT's closed record representation.
Preserves object identity, cycles, and slot boundness; copies SIMPLE-VECTOR and
CONS containers so closed records never leak into host structures; shares raw
typed arrays (such as u8/u64/bit vectors) without copying. Returns (VALUES LOWERED MEMO)."
  (let* ((plan (closed-unit-plan unit))
         (layouts (unit-plan-layouts plan))
         (by-name (make-hash-table :test #'eq)))
    (dolist (layout layouts)
      (setf (gethash (class-description-name layout) by-name) layout))
    (labels ((walk (val)
               (when (or (null val) (eq val t) (numberp val) (symbolp val)
                         (characterp val) (stringp val) (pathnamep val)
                         (packagep val) (functionp val))
                 (return-from walk val))
               (multiple-value-bind (cached present) (gethash val memo)
                 (when present (return-from walk cached)))
               (when (configuration-layout unit val)
                 (setf (gethash val memo) val)
                 (return-from walk val))
               (cond
                 ((typep val 'standard-object)
                  (let ((layout (gethash (class-name (class-of val)) by-name)))
                    (unless layout
                      (setf (gethash val memo) val)
                      (return-from walk val))
                    (let ((closed (funcall (class-description-allocator layout))))
                      (setf (gethash val memo) closed)
                      (dolist (slot (class-description-slots layout))
                        (let ((sname (slot-description-name slot)))
                          (if (slot-boundp val sname)
                              (let ((lv (walk (slot-value val sname)))
                                    (bacc (slot-description-bound-accessor slot)))
                                (funcall (fdefinition (list 'setf (slot-description-field slot)))
                                         lv closed)
                                (when bacc
                                  (let ((word (funcall bacc closed)))
                                    (funcall (fdefinition (list 'setf bacc))
                                             (logior word (ash 1 (slot-description-bound-bit slot)))
                                             closed))))
                              (when (null (slot-description-bound-accessor slot))
                                (unsupported :lower-unbound-slot
                                             "Host slot ~S on ~S is unbound, but closed layout requires it bound."
                                             sname (class-description-name layout))))))
                      closed)))
                 ((simple-vector-p val)
                  (let* ((len (length val))
                         (copy (make-array len)))
                    (setf (gethash val memo) copy)
                    (dotimes (i len copy)
                      (setf (svref copy i) (walk (svref val i))))))
                 ((and (arrayp val) (eq (array-element-type val) t))
                  (let* ((copy (make-array (array-dimensions val)
                                           :adjustable (adjustable-array-p val)
                                           :fill-pointer (and (array-has-fill-pointer-p val)
                                                              (fill-pointer val))))
                         (total (array-total-size val)))
                    (setf (gethash val memo) copy)
                    (dotimes (i total copy)
                      (setf (row-major-aref copy i) (walk (row-major-aref val i))))))
                 ((consp val)
                  (let ((cell (cons nil nil)))
                    (setf (gethash val memo) cell)
                    (setf (car cell) (walk (car val))
                          (cdr cell) (walk (cdr val)))
                    cell))
                 (t
                  ;; Typed arrays (u8/u64/bit vectors), external structs, etc.
                  (setf (gethash val memo) val)
                  val))))
      (values (walk value) memo))))

(defun prepare-configuration (unit roots declarations)
  (validate-role-declarations unit declarations)
  (let ((configuration (make-configuration
                        :unit unit
                        :roles (make-hash-table :test #'eq)
                        :fields (make-hash-table :test #'eq)
                        :inferred-roles (make-hash-table :test #'eq)
                        :inferred-fields (make-hash-table :test #'eq)))
        (seen (make-hash-table :test #'eq))
        (seen-containers (make-hash-table :test #'eq))
        (reachable-set (make-hash-table :test #'eq)))
    (labels ((record-vec-types (vec)
               (when (and (simple-vector-p vec) (plusp (length vec)) (component-vector-p unit vec))
                 (let ((non-null nil))
                   (loop for elem across vec do
                     (when elem
                       (pushnew (type-of elem) non-null :test #'eq)))
                   (when non-null
                     (setf (gethash vec (configuration-inferred-vector-types configuration))
                           (remove-duplicates
                            (append non-null
                                    (gethash vec (configuration-inferred-vector-types configuration)))
                            :test #'eq))
                     non-null))))
             (visit-value (val)
               (cond
                 ((or (null val) (runtime-arg-p val)) nil)
                 ((simple-vector-p val)
                  (unless (gethash val seen-containers)
                    (setf (gethash val seen-containers) t)
                    (record-vec-types val)
                    (loop for elem across val do (visit-value elem))))
                 ((consp val)
                  (unless (gethash val seen-containers)
                    (setf (gethash val seen-containers) t)
                    (visit-value (car val))
                    (visit-value (cdr val))))
                 (t (visit val))))
             (infer-slots (layout object)
               (let ((explicit (gethash object (configuration-roles configuration)))
                     (inferred-roles (configuration-inferred-roles configuration))
                     (inferred-fields (configuration-inferred-fields configuration))
                     (mut-types (configuration-inferred-mutable-types configuration))
                     (vec-slot-types (configuration-inferred-vector-slot-types configuration)))
                 (dolist (slot (class-description-slots layout))
                   (let ((sname (slot-description-name slot))
                         (field (slot-description-field slot))
                         (bound-acc (slot-description-bound-accessor slot)))
                     (when (or (null bound-acc)
                               (logbitp (slot-description-bound-bit slot)
                                        (funcall bound-acc object)))
                       (let ((val (funcall field object)))
                         (cond
                           ((and (slot-description-immutable-p slot)
                                 (not (assoc sname explicit)))
                            (cond
                              ((auto-inferrable-role-value-p unit val)
                               (let ((allowed (list val)))
                                 (push (cons sname allowed) (gethash object inferred-roles))
                                 (push (cons object allowed) (gethash field inferred-fields)))
                               (when (configuration-layout unit val)
                                 (visit-value val)))
                              ((and (simple-vector-p val) (component-vector-p unit val))
                               (let ((non-null (record-vec-types val)))
                                 (when non-null
                                   (dolist (ty non-null)
                                     (pushnew ty (gethash field vec-slot-types) :test #'eq))))
                               (visit-value val))
                              ((consp val) (visit-value val))))
                           ((not (assoc sname explicit))
                            ;; Mutable slot: never identity-seal; observe concrete types & traverse graph!
                            (cond
                              ((configuration-layout unit val)
                               (pushnew (type-of val) (gethash field mut-types) :test #'eq)
                               (visit-value val))
                              ((and (simple-vector-p val) (component-vector-p unit val))
                               (let ((non-null (record-vec-types val)))
                                 (when non-null
                                   (dolist (ty non-null)
                                     (pushnew ty (gethash field vec-slot-types) :test #'eq))))
                               (visit-value val))
                              ((consp val) (visit-value val)))))))))))
             (visit (object)
               (let ((layout (configuration-layout unit object)))
                 (when (and layout (not (gethash object seen)))
                   (setf (gethash object seen) t
                         (gethash (class-description-type layout) reachable-set) t)
                   (dolist (declaration declarations)
                     (when (member (first declaration) (class-description-cpl layout))
                       (dolist (group (rest declaration))
                         (dolist (val (register-role-group configuration layout object group))
                           (visit-value val)))))
                   (infer-slots layout object)))))
      (mapc #'visit-value roots))
    (setf (configuration-reachable-classes configuration)
          (loop for ty being the hash-keys of reachable-set collect ty))
    configuration))

(defun check-configuration-arguments (unit entry arguments)
  (let* ((plan (closed-unit-plan unit))
         (row (assoc entry (unit-plan-entries plan) :test #'equal))
         (domains (second row))
         (variable-arity-p (third row)))
    (unless (if variable-arity-p
                (>= (length arguments) (length domains))
                (= (length domains) (length arguments)))
      (unsupported :configuration-arguments
                   "Entry ~S expects ~:[~D~;at least ~D~] arguments."
                   entry variable-arity-p (length domains)))
    (loop for argument in arguments for domain in domains
          do (if (runtime-arg-p argument)
                 (let ((rty (resolve-runtime-arg-type unit (runtime-arg-type argument))))
                   (unless (handler-case (progn (subtypep rty t) t) (error () nil))
                     (unsupported :configuration-arguments
                                  "Invalid runtime argument type specifier ~S for ~S."
                                  (runtime-arg-type argument) entry))
                   (unless (or (eq domain t) (subtypep rty domain))
                     (unsupported :configuration-arguments
                                  "Runtime argument type ~S for ~S does not satisfy ~S."
                                  (runtime-arg-type argument) entry domain)))
                 (unless (typep argument domain)
                   (when (and (typep argument 'standard-object)
                              (find (class-name (class-of argument)) (unit-plan-layouts plan)
                                    :key #'class-description-name :test #'eq))
                     (unsupported :configuration-arguments
                                  "Argument for ~S is a host ~S instance; lower it first with SNOWGRAVE:LOWER-VALUE."
                                  entry (class-name (class-of argument))))
                   (unsupported :configuration-arguments "Argument for ~S does not satisfy ~S." entry domain))))))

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
