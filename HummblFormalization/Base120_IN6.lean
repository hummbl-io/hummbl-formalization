/-
# Base120 IN6: Inverse/Proof by Contradiction

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN6

/-- Stub for Inverse/Proof by Contradiction: two distinct constructors only. -/
inductive IN6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN6_is_defined : IN6Concept.base ≠ IN6Concept.transformed := by
  decide

end HummblFormalization.Base120.IN6
