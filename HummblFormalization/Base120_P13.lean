/-
# Base120 P13: Spatial Framing
-/
import Init

namespace HummblFormalization.Base120.P13

/-- Formal representation of Spatial Framing -/
inductive P13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P13_is_defined : P13Concept.base ≠ P13Concept.transformed := by
  decide

end HummblFormalization.Base120.P13
