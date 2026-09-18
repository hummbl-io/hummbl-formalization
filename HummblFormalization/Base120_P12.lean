/-
# Base120 P12: Temporal Framing
-/
import Init

namespace HummblFormalization.Base120.P12

/-- Formal representation of Temporal Framing -/
inductive P12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P12_is_defined : P12Concept.base ≠ P12Concept.transformed := by
  decide

end HummblFormalization.Base120.P12
