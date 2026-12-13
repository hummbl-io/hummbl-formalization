/-
# Base120 SY1: Leverage Points

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY1

/-- Stub for Leverage Points: two distinct constructors only. -/
inductive SY1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY1_is_defined : SY1Concept.base ≠ SY1Concept.transformed := by
  decide

end HummblFormalization.Base120.SY1
