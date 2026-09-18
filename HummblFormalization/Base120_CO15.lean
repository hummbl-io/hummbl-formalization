/-
# Base120 CO15: Combinatorial Design
-/
import Init

namespace HummblFormalization.Base120.CO15

/-- Formal representation of Combinatorial Design -/
inductive CO15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO15_is_defined : CO15Concept.base ≠ CO15Concept.transformed := by
  decide

end HummblFormalization.Base120.CO15
