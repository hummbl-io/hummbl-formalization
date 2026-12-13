/-
# Base120 SY3: Stocks & Flows

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY3

/-- Stub for Stocks & Flows: two distinct constructors only. -/
inductive SY3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY3_is_defined : SY3Concept.base ≠ SY3Concept.transformed := by
  decide

end HummblFormalization.Base120.SY3
