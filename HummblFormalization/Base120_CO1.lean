/-
# Base120 CO1: Synergy Principle

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.CO1

/-- Stub for Synergy Principle: two distinct constructors only. -/
inductive CO1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO1_is_defined : CO1Concept.base ≠ CO1Concept.transformed := by
  decide

end HummblFormalization.Base120.CO1
