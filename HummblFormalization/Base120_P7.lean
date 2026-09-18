/-
# Base120 P7: Perspective Switching
-/
import Init

namespace HummblFormalization.Base120.P7

/-- Formal representation of Perspective Switching -/
inductive P7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P7_is_defined : P7Concept.base ≠ P7Concept.transformed := by
  decide

end HummblFormalization.Base120.P7
