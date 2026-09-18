/-
# Base120 P14: Reference Class Framing
-/
import Init

namespace HummblFormalization.Base120.P14

/-- Formal representation of Reference Class Framing -/
inductive P14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P14_is_defined : P14Concept.base ≠ P14Concept.transformed := by
  decide

end HummblFormalization.Base120.P14
