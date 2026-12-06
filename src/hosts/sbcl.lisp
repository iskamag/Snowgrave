(in-package #:snowgrave)

(defmethod normalize-host-declaration ((name (eql 'sb-c::no-debug)) declaration)
  (declare (ignore name declaration)) nil)

(defmethod normalize-host-operation ((operator (eql 'sb-kernel:unaligned-dx-cons)) form)
  (declare (ignore operator))
  ;; LOOP's temporary collection head. Its surrounding DYNAMIC-EXTENT
  ;; declaration still expresses the lifetime of this ordinary cons.
  `(cons ,(second form) nil))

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

(defmethod normalize-host-operation ((operator (eql 'sb-c::check-ds-list/&key)) form)
  (declare (ignore operator))
  (let ((input (gensym "INPUT")) (tail (gensym "TAIL")) (count (gensym "COUNT"))
        (min-v (gensym "MIN")) (max-v (gensym "MAX")) (keys (gensym "KEYS"))
        (ktail (gensym "KTAIL")) (scan (gensym "SCAN")) (allow (gensym "ALLOW")))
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
           (let ((,allow nil))
             (loop for ,scan on ,ktail by #'cddr
                   when (and (eq (car ,scan) :allow-other-keys) (cadr ,scan))
                     do (setf ,allow t))
             (unless ,allow
               (loop for ,scan on ,ktail by #'cddr
                     unless (or (eq (car ,scan) :allow-other-keys)
                                (find (car ,scan) ,keys :test #'eq))
                       do (error 'program-error)))))
         ,input))))
