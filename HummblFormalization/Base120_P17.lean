/-
# Base120 P17: Frame Control & Reframing
-/
import Init

namespace HummblFormalization.Base120.P17

/-- Formal representation of Frame Control & Reframing -/
inductive P17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P17_is_defined : P17Concept.base ≠ P17Concept.transformed := by
  decide

end HummblFormalization.Base120.P17
