/-
# Base120 DE12: Constraint Isolation
-/
import Init

namespace HummblFormalization.Base120.DE12

/-- Formal representation of Constraint Isolation -/
inductive DE12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE12_is_defined : DE12Concept.base ≠ DE12Concept.transformed := by
  decide

end HummblFormalization.Base120.DE12
