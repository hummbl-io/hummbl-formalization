/-
# Base120 CO15: Combinatorial Design

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.CO15

/-- Stub for Combinatorial Design: two distinct constructors only. -/
inductive CO15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO15_is_defined : CO15Concept.base ≠ CO15Concept.transformed := by
  decide

end HummblFormalization.Base120.CO15
