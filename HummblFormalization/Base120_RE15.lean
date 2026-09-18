/-
# Base120 RE15: Convergence-Divergence Cycling
-/
import Init

namespace HummblFormalization.Base120.RE15

/-- Formal representation of Convergence-Divergence Cycling -/
inductive RE15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE15_is_defined : RE15Concept.base ≠ RE15Concept.transformed := by
  decide

end HummblFormalization.Base120.RE15
