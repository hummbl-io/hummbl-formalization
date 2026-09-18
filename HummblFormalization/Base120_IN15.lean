/-
# Base120 IN15: Constraint Reversal
-/
import Init

namespace HummblFormalization.Base120.IN15

/-- Formal representation of Constraint Reversal -/
inductive IN15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN15_is_defined : IN15Concept.base ≠ IN15Concept.transformed := by
  decide

end HummblFormalization.Base120.IN15
