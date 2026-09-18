/-
# Base120 SY10: Causal Loop Diagrams
-/
import Init

namespace HummblFormalization.Base120.SY10

/-- Formal representation of Causal Loop Diagrams -/
inductive SY10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY10_is_defined : SY10Concept.base ≠ SY10Concept.transformed := by
  decide

end HummblFormalization.Base120.SY10
