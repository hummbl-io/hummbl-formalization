/-
# Base120 SY1: Leverage Points
-/
import Init

namespace HummblFormalization.Base120.SY1

/-- Formal representation of Leverage Points -/
inductive SY1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY1_is_defined : SY1Concept.base ≠ SY1Concept.transformed := by
  decide

end HummblFormalization.Base120.SY1
