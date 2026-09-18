/-
# Base120 P2: Stakeholder Mapping
-/
import Init

namespace HummblFormalization.Base120.P2

/-- Formal representation of Stakeholder Mapping -/
inductive P2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P2_is_defined : P2Concept.base ≠ P2Concept.transformed := by
  decide

end HummblFormalization.Base120.P2
