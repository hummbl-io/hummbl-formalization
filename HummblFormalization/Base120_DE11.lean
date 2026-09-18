/-
# Base120 DE11: Scope Delimitation
-/
import Init

namespace HummblFormalization.Base120.DE11

/-- Formal representation of Scope Delimitation -/
inductive DE11Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE11_is_defined : DE11Concept.base ≠ DE11Concept.transformed := by
  decide

end HummblFormalization.Base120.DE11
