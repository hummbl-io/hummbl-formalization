/-
# Base120 P18: Boundary Object Selection
-/
import Init

namespace HummblFormalization.Base120.P18

/-- Formal representation of Boundary Object Selection -/
inductive P18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P18_is_defined : P18Concept.base ≠ P18Concept.transformed := by
  decide

end HummblFormalization.Base120.P18
