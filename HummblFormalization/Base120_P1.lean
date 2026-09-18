/-
# Base120 P1: First Principles Framing
-/
import Init

namespace HummblFormalization.Base120.P1

/-- Formal representation of First Principles Framing -/
inductive P1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P1_is_defined : P1Concept.base ≠ P1Concept.transformed := by
  decide

end HummblFormalization.Base120.P1
