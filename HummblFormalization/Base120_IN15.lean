/-
# Base120 IN15: Constraint Reversal

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN15

/-- Stub for Constraint Reversal: two distinct constructors only. -/
inductive IN15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN15_is_defined : IN15Concept.base ≠ IN15Concept.transformed := by
  decide

end HummblFormalization.Base120.IN15
