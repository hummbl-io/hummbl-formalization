/-
# Base120 IN9: Backward Induction
-/
import Init

namespace HummblFormalization.Base120.IN9

/-- Formal representation of Backward Induction -/
inductive IN9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN9_is_defined : IN9Concept.base ≠ IN9Concept.transformed := by
  decide

end HummblFormalization.Base120.IN9
