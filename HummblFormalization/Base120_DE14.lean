/-
# Base120 DE14: Variable Control & Isolation
-/
import Init

namespace HummblFormalization.Base120.DE14

/-- Formal representation of Variable Control & Isolation -/
inductive DE14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE14_is_defined : DE14Concept.base ≠ DE14Concept.transformed := by
  decide

end HummblFormalization.Base120.DE14
