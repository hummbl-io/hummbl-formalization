/-
# Base120 RE3: Meta-Learning (Learn-to-Learn)
-/
import Init

namespace HummblFormalization.Base120.RE3

/-- Formal representation of Meta-Learning (Learn-to-Learn) -/
inductive RE3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE3_is_defined : RE3Concept.base ≠ RE3Concept.transformed := by
  decide

end HummblFormalization.Base120.RE3
