/-
# Base120 DE18: Scenario Decomposition
-/
import Init

namespace HummblFormalization.Base120.DE18

/-- Formal representation of Scenario Decomposition -/
inductive DE18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE18_is_defined : DE18Concept.base ≠ DE18Concept.transformed := by
  decide

end HummblFormalization.Base120.DE18
