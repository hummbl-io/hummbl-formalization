/-
# Base120 CO9: Interface Contracts
-/
import Init

namespace HummblFormalization.Base120.CO9

/-- Formal representation of Interface Contracts -/
inductive CO9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO9_is_defined : CO9Concept.base ≠ CO9Concept.transformed := by
  decide

end HummblFormalization.Base120.CO9
