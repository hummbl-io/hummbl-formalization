/-
# Base120 DE15: Decision Tree Expansion

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE15

/-- Stub for Decision Tree Expansion: two distinct constructors only. -/
inductive DE15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE15_is_defined : DE15Concept.base ≠ DE15Concept.transformed := by
  decide

end HummblFormalization.Base120.DE15
