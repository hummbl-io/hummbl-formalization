/-
# Base120 DE12: Constraint Isolation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE12

/-- Stub for Constraint Isolation: two distinct constructors only. -/
inductive DE12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE12_is_defined : DE12Concept.base ≠ DE12Concept.transformed := by
  decide

end HummblFormalization.Base120.DE12
