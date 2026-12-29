(in-package #:snowgrave)

(defmethod normalize-host-declaration ((name (eql 'sb-c::no-debug)) declaration)
  (declare (ignore name declaration)) nil)

(defmethod normalize-host-declaration ((name (eql 'sb-pcl::%variable-rebinding)) declaration)
  (declare (ignore name declaration)) nil)

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:unaligned-dx-cons)) form)
  (declare (ignore operator))
  ;; LOOP's temporary collection head. Its surrounding DYNAMIC-EXTENT
  ;; declaration still expresses the lifetime of this ordinary cons.
  `(cons ,(second form) nil))

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:%rplacd)) form)
  (declare (ignore operator))
  ;; SBCL expands LOOP append/collect/nconc into %RPLACD, which returns VAL.
  (let ((cons (gensym "CONS")) (val (gensym "VAL")))
    `(let ((,cons ,(second form)) (,val ,(third form)))
       (rplacd ,cons ,val)
       ,val)))

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:%rplaca)) form)
  (declare (ignore operator))
  (let ((cons (gensym "CONS")) (val (gensym "VAL")))
    `(let ((,cons ,(second form)) (,val ,(third form)))
       (rplaca ,cons ,val)
       ,val)))

(defmethod normalize-host-operation ((operator (eql 'sb-impl::xsubtract)) form)
  (declare (ignore operator))
  (let ((delta (gensym "DELTA")) (old (gensym "OLD")))
    `(let ((,delta ,(second form)) (,old ,(third form))) (- ,old ,delta))))

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:the*)) form)
  (declare (ignore operator))
  `(the ,(first (second form)) ,(third form)))

(defmethod normalize-host-operation ((operator (eql 'sb-ext:truly-the)) form)
  (declare (ignore operator))
  `(the ,(second form) ,(third form)))

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:%puthash)) form)
  (declare (ignore operator))
  (let ((key (gensym "KEY")) (table (gensym "TABLE")) (value (gensym "VALUE")))
    `(let ((,key ,(second form)) (,table ,(third form)) (,value ,(fourth form)))
       (setf (gethash ,key ,table) ,value))))

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:ecase-failure)) form)
  (declare (ignore operator))
  `(error 'type-error :datum ,(second form) :expected-type (cons 'member ,(third form))))

(defmethod normalize-host-operation ((operator (eql 'sb-c::check-ds-list)) form)
  (declare (ignore operator))
  (let ((input (gensym "INPUT")) (tail (gensym "TAIL")) (count (gensym "COUNT")))
    `(let ((,input ,(second form)))
       (let ((,tail ,input) (,count 0))
         (loop while (consp ,tail) do (setf ,tail (cdr ,tail) ,count (1+ ,count)))
         (unless (and (null ,tail) (<= ,(third form) ,count ,(fourth form)))
           (error 'program-error))
         ,input))))

(defmethod normalize-host-operation ((operator (eql 'sb-c::check-ds-list/&rest)) form)
  (declare (ignore operator))
  (let ((input (gensym "INPUT")) (tail (gensym "TAIL")) (count (gensym "COUNT"))
        (min-v (gensym "MIN")) (max-v (gensym "MAX")))
    `(let ((,input ,(second form)) (,min-v ,(third form)) (,max-v ,(fourth form)))
       (let ((,tail ,input) (,count 0))
         (loop while (and (< ,count ,max-v) (consp ,tail))
               do (setf ,tail (cdr ,tail) ,count (1+ ,count)))
         (unless (or (= ,count ,max-v)
                     (and (>= ,count ,min-v) (null ,tail)))
           (error 'program-error))
         ,input))))

(defun sbcl-tree-contains-p (tree targets)
  (cond ((consp tree)
         (or (sbcl-tree-contains-p (car tree) targets)
             (sbcl-tree-contains-p (cdr tree) targets)))
        (t (member tree targets :test #'eq))))

(defun sbcl-replace-unbound-markers (form marker)
  (cond ((atom form) form)
        ((eq (first form) 'quote) form)
        ((eq (first form) 'sb-kernel:make-unbound-marker) marker)
        ((eq (first form) 'sb-int:unbound-marker-p)
         `(eq ,(sbcl-replace-unbound-markers (second form) marker) ,marker))
        (t (cons (sbcl-replace-unbound-markers (car form) marker)
                 (sbcl-replace-unbound-markers (cdr form) marker)))))

(defmethod normalize-host-operation ((operator (eql 'sb-int:binding*)) form)
  (declare (ignore operator))
  (if (sbcl-tree-contains-p form '(sb-kernel:make-unbound-marker sb-int:unbound-marker-p))
      (let ((marker (gensym "UNBOUND-MARKER")))
        `(let ((,marker (cons nil nil)))
           (declare (dynamic-extent ,marker))
           ,(sbcl-replace-unbound-markers (macroexpand-1 form) marker)))
      form))

(defmethod normalize-host-operation ((operator (eql 'sb-c::check-ds-list/&key)) form)
  (declare (ignore operator))
  (let ((input (gensym "INPUT")) (tail (gensym "TAIL")) (count (gensym "COUNT"))
        (min-v (gensym "MIN")) (max-v (gensym "MAX")) (keys (gensym "KEYS"))
        (ktail (gensym "KTAIL")) (scan (gensym "SCAN"))
        (allow-seen (gensym "ALLOW-SEEN")) (allow (gensym "ALLOW")))
    `(let ((,input ,(second form)) (,min-v ,(third form)) (,max-v ,(fourth form))
           (,keys ,(sixth form)))
       (let ((,tail ,input) (,count 0) (,ktail nil))
         (loop while (consp ,tail) do
           (when (= ,count ,max-v) (setf ,ktail ,tail))
           (setf ,tail (cdr ,tail) ,count (1+ ,count)))
         (unless (and (null ,tail) (>= ,count ,min-v)
                      (or (<= ,count ,max-v) (evenp (- ,count ,max-v))))
           (error 'program-error))
         (when (and ,keys (> ,count ,max-v))
           (let ((,allow-seen nil) (,allow nil))
             ;; ANSI CL 3.4.1.4.1: leftmost :ALLOW-OTHER-KEYS pair takes precedence.
             (loop for ,scan on ,ktail by #'cddr
                   when (and (not ,allow-seen) (eq (car ,scan) :allow-other-keys))
                     do (setf ,allow-seen t
                              ,allow (not (null (cadr ,scan)))))
             (unless ,allow
               (loop for ,scan on ,ktail by #'cddr
                     unless (or (eq (car ,scan) :allow-other-keys)
                                (find (car ,scan) ,keys :test #'eq))
                       do (error 'program-error)))))
         ,input))))
