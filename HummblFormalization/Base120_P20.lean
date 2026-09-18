/-
# Base120 P20: Worldview Articulation
-/
import Init

namespace HummblFormalization.Base120.P20

/-- Formal representation of Worldview Articulation -/
inductive P20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P20_is_defined : P20Concept.base ≠ P20Concept.transformed := by
  decide

end HummblFormalization.Base120.P20
