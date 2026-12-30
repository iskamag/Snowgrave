(in-package #:snowgrave.tests)

(defun control-tests ()
  (multiple-value-bind (unit package)
      (make-fixture
       :control
       "((defclass cell () ((value :initarg :value :reader value)))
          (defgeneric leave (object))
          (defmethod leave :around ((object cell))
            (snowgrave.tests::note-event :enter)
            (unwind-protect (call-next-method) (snowgrave.tests::note-event :cleanup)))
          (defmethod leave :after ((object cell)) (snowgrave.tests::note-event :after))
          (defmethod leave ((object cell)) (throw 'done (values (value object) :escape)))
          (defun entry (n) (catch 'done (leave (make-instance 'cell :value n)))))"
       "(entry)" "((entry (number)))" "(value leave)" :universe "(cell number)"
       :external '(note-event))
    (compare-entry unit package "ENTRY" '(17) '((17 :escape) (:enter :cleanup)))))

(defun binding-tests ()
  (multiple-value-bind (unit package)
      (make-fixture
       :bindings
       "((defgeneric operation (x))
          (defmethod operation ((x number)) (+ x 100))
          (defun helper (x) (operation x))
          (defun entry (n)
            (let ((operation 3) (helper 4))
              (flet ((operation (x) (+ x 1)) (helper (x) (+ x 2)))
                (values operation helper (operation n) (funcall #'helper n)))))
          (defparameter *offset* 10)
          (defun read-offset () *offset*)
          (defun keyword-offset (&key (*offset* 3)) (read-offset))
          (defun dynamic-entry (n)
            (values (read-offset)
                    (let ((*offset* n)) (read-offset))
                    (read-offset) (keyword-offset :*offset* n) (read-offset)))
          (defun external-callback (n)
            (flet ((snowgrave.tests::external-operation (x) (+ x 1)))
              (values (funcall 'snowgrave.tests::external-operation n)
                      (mapcar 'snowgrave.tests::external-operation (list n))
                      (funcall #'snowgrave.tests::external-operation n))))
          (defun external-timing (n)
            (funcall 'snowgrave.tests::external-operation
                     (snowgrave.tests::switch-external-operation n))))"
       "(entry dynamic-entry external-callback external-timing)"
       "((entry (number)) (dynamic-entry (number)) (external-callback (number)) (external-timing (number)))"
       "(operation)" :universe "(number)"
       :external '(external-operation switch-external-operation))
    (compare-entry unit package "ENTRY" '(7) '((3 4 8 9) nil))
    (compare-entry unit package "DYNAMIC-ENTRY" '(27) '((10 27 10 27 10) nil))
    (compare-entry unit package "EXTERNAL-CALLBACK" '(7) '((107 (107) 8) nil))
    ;; A quoted symbol resolves its global function after argument evaluation.
    ;; Reset before each call so the open run cannot prepare the closed run.
    (let ((original (fdefinition 'external-operation))
          (name (find-symbol "EXTERNAL-TIMING" package)))
      (unwind-protect
           (let ((open (observed-call (fdefinition name) '(7))))
             (check (equal open '((207) nil)) "Open symbol-designator lookup happened too early")
             (setf (fdefinition 'external-operation) original)
             (check (equal open (observed-call (snowgrave:unit-function unit name) '(7)))
                    "Closing changed global symbol-designator lookup timing"))
        (setf (fdefinition 'external-operation) original)))))

(defun constant-tests ()
  (multiple-value-bind (unit package)
      (make-fixture
       :constant-order
       "((defconstant +base+ 17)
          (defun make-offset () (+ +base+ 15))
          (defconstant +offset+ (make-offset))
          (defun entry () (+ +base+ +offset+)))"
       "(entry)" "((entry ()))" "()")
    (compare-entry unit package "ENTRY" nil '((49) nil)))
  (multiple-value-bind (unit package)
      (make-fixture
       :constant-generated-code
       "((defconstant +base+ 17)
          (defclass cell () ((value :initform +base+ :reader value)))
          (defgeneric total (object))
          (defmethod total ((object cell)) (+ +base+ (value object)))
          (defun entry () (total (make-instance 'cell))))"
       "(entry)" "((entry ()))" "(value total)")
    (compare-entry unit package "ENTRY" nil '((34) nil)))
  ;; The builder installs this constant before closed rewriting refuses the
  ;; EVAL call. Cleanup must preserve the original condition.
  (check-signals (snowgrave:snowgrave-error :open-operation)
    (make-fixture :constant-cleanup
                  "((defconstant +base+ 17) (defun entry () (eval '+base+)))"
                  "(entry)" "((entry ()))" "()")
    "Constant cleanup lost the original EVAL refusal"))

(defun frozen-macro-tests ()
  ;; Do not evaluate an independent open fixture first: that would expand the
  ;; stateful macro against different build inputs than the snapshot under test.
  (let* ((number (incf *fixture-sequence*))
         (package (make-package (format nil "SNOWGRAVE.CORE.FIXTURE.~D" number) :use '("COMMON-LISP")))
         (forms (fixture-read package
                 "((defgeneric version ())
                    (defmethod version ()
                      (return-from version (values (snowgrave.tests::snapshot-token) :snapshot)))
                    (defun entry () (return-from entry (version))))"))
         (*macro-expansion-count* 0)
         (unit (snowgrave:close-source-unit
                (list :forms forms) :unit-name (list :core :frozen-macro number)
                :closed-classes nil :closed-generics (fixture-read package "(version)")
                :universe nil :entries (fixture-read package "(entry)")
                :external-domains (fixture-read package "((entry ()))")))
         (entry (snowgrave:unit-function unit (find-symbol "ENTRY" package))))
    (check (= 1 *macro-expansion-count*) "Owned macro expanded ~D times while closing" *macro-expansion-count*)
    (check (equal '(1 :snapshot) (multiple-value-list (funcall entry)))
           "Zero-argument effective method did not retain the frozen expansion")
    (check (equal '(1 :snapshot) (multiple-value-list (funcall entry)))
           "Repeated call changed the frozen expansion")
    (check (= 1 *macro-expansion-count*) "Runtime call expanded source again")))

(defun declaim-and-destructuring-tests ()
  (multiple-value-bind (unit package)
      (make-fixture
       :declaim-and-destructuring
       "((defclass node () ((v :type fixnum :initarg :v :initform 0 :reader node-v)))
          (declaim (inline add-pair)
                   (notinline scale-pair)
                   (ftype (function (fixnum fixnum) fixnum) add-pair)
                   (ftype (function (node) fixnum) read-node)
                   (ftype (function ((or null node)) fixnum) read-maybe-node))
          (defun add-pair (a b) (+ a b))
          (defun scale-pair (n k) (* n k))
          (defun read-node (n)
            (declare (node n))
            \"Interleaved docstring.\"
            (declare (ignorable n))
            (node-v n))
          (defun read-maybe-node (n)
            (if n (read-node n) 0))
          (defun make-node-val (n)
            (+ (read-node (make-instance 'node :v n))
               (read-maybe-node nil)))
          (defun dflt () 42)
          (defun unpack-fixed (pair)
            (destructuring-bind (a b) pair
              (add-pair a b)))
          (defun unpack-rest (items)
            (destructuring-bind (head &rest tail) items
              (scale-pair head (length tail))))
          (defun unpack-key (items)
            (destructuring-bind (tag &key (step 1) &allow-other-keys) items
              (list tag (+ step 10))))
          (defun unpack-key-strict (items)
            (destructuring-bind (a &key (b 0)) items
              (list a b)))
          (defun unpack-key-supplied (items)
            (destructuring-bind (&key (a (dflt) ap) ((:k c) 9 cp)) items
              (list a ap c cp))))"
       "(make-node-val unpack-fixed unpack-rest unpack-key unpack-key-strict unpack-key-supplied)"
       "((make-node-val (fixnum)) (unpack-fixed (list)) (unpack-rest (list))
          (unpack-key (list)) (unpack-key-strict (list)) (unpack-key-supplied (list)))"
       "(node-v)")
    (compare-entry unit package "MAKE-NODE-VAL" '(7) '((7) nil))
    (compare-entry unit package "UNPACK-FIXED" '((3 4)) '((7) nil))
    (compare-entry unit package "UNPACK-REST" '((5 a b c)) '((15) nil))
    (compare-entry unit package "UNPACK-KEY" '((:ok :step 7 :extra 99)) '(((:ok 17)) nil))
    (compare-entry unit package "UNPACK-KEY" '((:default)) '(((:default 11)) nil))
    (compare-entry unit package "UNPACK-KEY-SUPPLIED" '(()) '(((42 nil 9 nil)) nil))
    (compare-entry unit package "UNPACK-KEY-SUPPLIED" '((:a nil :k 3)) '(((nil t 3 t)) nil))
    (check-signals (error)
      (funcall (snowgrave:unit-function unit (find-symbol "UNPACK-FIXED" package)) '(1))
      "DESTRUCTURING-BIND accepted an under-length list")
    (check-signals (error)
      (funcall (snowgrave:unit-function unit (find-symbol "UNPACK-FIXED" package)) '(1 2 3))
      "DESTRUCTURING-BIND accepted an over-length list")
    ;; ANSI CL 3.4.1.4.1: leftmost :ALLOW-OTHER-KEYS pair takes precedence.
    (check-signals (error)
      (funcall (snowgrave:unit-function unit (find-symbol "UNPACK-KEY-STRICT" package))
               '(1 :allow-other-keys nil :allow-other-keys t :bogus 2))
      "DESTRUCTURING-BIND ignored leftmost :ALLOW-OTHER-KEYS NIL"))
  (labels ((close-only (tag source)
             (let* ((number (incf *fixture-sequence*))
                    (package (make-package (format nil "SNOWGRAVE.CORE.FIXTURE.~D" number)
                                           :use '("COMMON-LISP")))
                    (forms (fixture-read package source)))
               (snowgrave:close-source-unit
                (list :forms forms)
                :unit-name (list :core tag number)
                :closed-classes nil
                :closed-generics nil
                :universe nil
                :entries (fixture-read package "(entry)")
                :external-domains (fixture-read package "((entry ()))")))))
    (check-signals (snowgrave:snowgrave-error :definition)
      (close-only :unsupported-declaim
                  "((declaim (special *x*)) (defun entry () 1))")
      "Unsupported DECLAIM specifier bypassed admission")
    (check-signals (snowgrave:snowgrave-error :definition)
      (close-only :unowned-declaim
                  "((declaim (ftype (function (cons) fixnum) cl:car)) (defun entry () 1))")
      "DECLAIM targeting non-owned CL function bypassed admission")
    (check-signals (snowgrave:snowgrave-error :definition)
      (close-only :malformed-optimize-declaim
                  "((declaim (optimize (speed))) (defun entry () 1))")
      "Malformed DECLAIM OPTIMIZE specifier bypassed admission")
    ;; Top-level (DECLAIM (OPTIMIZE ...)) must never mutate host global compiler policy.
    #+sbcl
    (let ((safety-before (sb-c::policy-quality sb-c::*policy* 'safety))
          (debug-before (sb-c::policy-quality sb-c::*policy* 'debug)))
      (close-only :optimize-no-leak-ok
                  "((declaim (optimize (safety 0) (debug 0))) (defun entry () 1))")
      (check (and (= safety-before (sb-c::policy-quality sb-c::*policy* 'safety))
                  (= debug-before (sb-c::policy-quality sb-c::*policy* 'debug)))
             "DECLAIM OPTIMIZE leaked into host SBCL global policy on close")
      (check-signals (snowgrave:snowgrave-error :open-operation)
        (close-only :optimize-no-leak-fail
                    "((declaim (optimize (safety 0) (debug 0))) (defun entry () (eval 1)))")
        "EVAL unit failed to signal :open-operation")
      (check (and (= safety-before (sb-c::policy-quality sb-c::*policy* 'safety))
                  (= debug-before (sb-c::policy-quality sb-c::*policy* 'debug)))
             "DECLAIM OPTIMIZE leaked into host SBCL global policy on failed close"))
    #+ccl
    (let ((safety-before ccl::*nx-safety*)
          (debug-before ccl::*nx-debug*))
      (close-only :optimize-no-leak-ok
                  "((declaim (optimize (safety 0) (debug 0))) (defun entry () 1))")
      (check (and (= safety-before ccl::*nx-safety*)
                  (= debug-before ccl::*nx-debug*))
             "DECLAIM OPTIMIZE leaked into host CCL global policy"))
    ;; LOOP append/nconc expands to SB-KERNEL:%RPLACD on SBCL; must close & preserve semantics.
    (multiple-value-bind (unit package)
        (make-fixture :loop-append-rplacd
                      "((defun entry (plist)
                          (loop for (k v) on plist by #'cddr
                                unless (eq k :skip)
                                append (list k v))))"
                      "(entry)" "((entry (list)))" "()")
      (check (equal '(:a 1 :b 3)
                    (funcall (snowgrave:unit-function unit (find-symbol "ENTRY" package))
                             '(:a 1 :skip 2 :b 3)))
             "LOOP append failed after %RPLACD host normalization")))
  ;; ASDF-SOURCE-FILES helper: preserves system order, modules, :if-feature, dedup, and :exclude.
  (let* ((all (snowgrave:asdf-source-files :snowgrave))
         (dedup (snowgrave:asdf-source-files '(:snowgrave :snowgrave)))
         (filtered (snowgrave:asdf-source-files
                    :snowgrave
                    :exclude (list "package" "unit.lisp" "src/specialization/facts.lisp"
                                   (car (last all))))))
    (check (and (plusp (length all))
                (every #'pathnamep all)
                (string-equal "package.lisp" (file-namestring (first all)))
                (string-equal "configuration-entry.lisp" (file-namestring (car (last all)))))
           "ASDF-SOURCE-FILES lost ordering or pathnames for :SNOWGRAVE")
    (check (some (lambda (p) (string-equal "forms.lisp" (file-namestring p))) all)
           "ASDF-SOURCE-FILES did not descend into nested ASDF modules")
    (check (= (length all) (length dedup))
           "ASDF-SOURCE-FILES did not deduplicate repeated systems")
    (check (= (- (length all) 4) (length filtered))
           "ASDF-SOURCE-FILES :EXCLUDE removed ~D files instead of 4"
           (- (length all) (length filtered)))))
