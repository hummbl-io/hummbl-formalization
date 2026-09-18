/-
# Base120 DE15: Decision Tree Expansion
-/
import Init

namespace HummblFormalization.Base120.DE15

/-- Formal representation of Decision Tree Expansion -/
inductive DE15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE15_is_defined : DE15Concept.base ≠ DE15Concept.transformed := by
  decide

end HummblFormalization.Base120.DE15
