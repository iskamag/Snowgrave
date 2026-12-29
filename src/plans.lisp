(in-package #:snowgrave)

;;; Internal compiler contracts. Only DISPATCH-CUT contains live MOP objects;
;;; retained unit plans contain source, names, types, and ordinary layout data.
(defstruct unit-plan
  package generics special-variables entries slots accessor-functions inline-functions
  slow-paths construction-functions layouts
  struct-accessors struct-accessor-table struct-predicates struct-types
  function-sources direct-methods direct-call-op record-typep-op)
(defstruct generic-plan
  name source required optional variable-tail arguments optional-count overflow axes clauses)
(defstruct generic-clause indices body direct-body)
(defstruct slot-plan name operation slot arguments invalid object value cases)
(defstruct slot-case type predicate field (value-type t) (declared-type t)
           (index 0) bound-accessor (never-unbound-p nil) body)
(defstruct dispatch-cut kind type class excluded)
(defstruct dispatch-domain kind type excluded)
(defstruct lambda-shape required optional rest keyp keys allow)
(defstruct mutation-dependency owners (unknown nil :type boolean))
(defstruct function-source form normalized)
