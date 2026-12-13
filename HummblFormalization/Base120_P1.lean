/-
# Base120 P1: First Principles Framing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P1

/-- Stub for First Principles Framing: two distinct constructors only. -/
inductive P1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P1_is_defined : P1Concept.base ≠ P1Concept.transformed := by
  decide

end HummblFormalization.Base120.P1
