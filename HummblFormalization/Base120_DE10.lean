/-
# Base120 DE10: Abstraction Laddering
-/
import Init

namespace HummblFormalization.Base120.DE10

/-- Formal representation of Abstraction Laddering -/
inductive DE10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE10_is_defined : DE10Concept.base ≠ DE10Concept.transformed := by
  decide

end HummblFormalization.Base120.DE10
