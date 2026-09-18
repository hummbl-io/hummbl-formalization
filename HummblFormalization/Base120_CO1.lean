/-
# Base120 CO1: Synergy Principle
-/
import Init

namespace HummblFormalization.Base120.CO1

/-- Formal representation of Synergy Principle -/
inductive CO1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO1_is_defined : CO1Concept.base ≠ CO1Concept.transformed := by
  decide

end HummblFormalization.Base120.CO1
