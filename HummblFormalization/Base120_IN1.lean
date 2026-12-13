/-
# Base120 IN1: Subtractive Thinking

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN1

/-- Stub for Subtractive Thinking: two distinct constructors only. -/
inductive IN1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN1_is_defined : IN1Concept.base ≠ IN1Concept.transformed := by
  decide

end HummblFormalization.Base120.IN1
