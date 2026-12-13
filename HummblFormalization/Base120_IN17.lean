/-
# Base120 IN17: Counterfactual Negation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN17

/-- Stub for Counterfactual Negation: two distinct constructors only. -/
inductive IN17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN17_is_defined : IN17Concept.base ≠ IN17Concept.transformed := by
  decide

end HummblFormalization.Base120.IN17
