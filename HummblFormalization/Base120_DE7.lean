/-
# Base120 DE7: Pareto Decomposition (80/20)
-/
import Init

namespace HummblFormalization.Base120.DE7

/-- Formal representation of Pareto Decomposition (80/20) -/
inductive DE7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE7_is_defined : DE7Concept.base ≠ DE7Concept.transformed := by
  decide

end HummblFormalization.Base120.DE7
