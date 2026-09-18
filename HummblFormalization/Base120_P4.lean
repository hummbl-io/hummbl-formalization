/-
# Base120 P4: Lens Shifting
-/
import Init

namespace HummblFormalization.Base120.P4

/-- Formal representation of Lens Shifting -/
inductive P4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P4_is_defined : P4Concept.base ≠ P4Concept.transformed := by
  decide

end HummblFormalization.Base120.P4
