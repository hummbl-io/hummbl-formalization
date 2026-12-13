/-
# Base120 IN8: Contrapositive Reasoning

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN8

/-- Stub for Contrapositive Reasoning: two distinct constructors only. -/
inductive IN8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN8_is_defined : IN8Concept.base ≠ IN8Concept.transformed := by
  decide

end HummblFormalization.Base120.IN8
