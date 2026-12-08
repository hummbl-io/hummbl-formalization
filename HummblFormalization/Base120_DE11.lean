/-
# Base120 DE11: Scope Delimitation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE11

/-- Stub for Scope Delimitation: two distinct constructors only. -/
inductive DE11Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE11_is_defined : DE11Concept.base ≠ DE11Concept.transformed := by
  decide

end HummblFormalization.Base120.DE11
