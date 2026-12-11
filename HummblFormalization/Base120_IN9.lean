/-
# Base120 IN9: Backward Induction

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN9

/-- Stub for Backward Induction: two distinct constructors only. -/
inductive IN9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN9_is_defined : IN9Concept.base ≠ IN9Concept.transformed := by
  decide

end HummblFormalization.Base120.IN9
