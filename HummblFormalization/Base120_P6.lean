/-
# Base120 P6: Point-of-View Anchoring

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P6

/-- Stub for Point-of-View Anchoring: two distinct constructors only. -/
inductive P6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P6_is_defined : P6Concept.base ≠ P6Concept.transformed := by
  decide

end HummblFormalization.Base120.P6
