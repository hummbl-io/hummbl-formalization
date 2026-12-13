/-
# Base120 IN13: Opportunity Cost Focus

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN13

/-- Stub for Opportunity Cost Focus: two distinct constructors only. -/
inductive IN13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN13_is_defined : IN13Concept.base ≠ IN13Concept.transformed := by
  decide

end HummblFormalization.Base120.IN13
