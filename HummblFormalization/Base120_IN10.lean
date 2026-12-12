/-
# Base120 IN10: Red Teaming

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN10

/-- Stub for Red Teaming: two distinct constructors only. -/
inductive IN10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN10_is_defined : IN10Concept.base ≠ IN10Concept.transformed := by
  decide

end HummblFormalization.Base120.IN10
