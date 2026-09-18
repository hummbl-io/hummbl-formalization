/-
# Base120 P5: Empathy Mapping
-/
import Init

namespace HummblFormalization.Base120.P5

/-- Formal representation of Empathy Mapping -/
inductive P5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P5_is_defined : P5Concept.base ≠ P5Concept.transformed := by
  decide

end HummblFormalization.Base120.P5
