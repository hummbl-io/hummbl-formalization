/-
# Base120 IN2: Premortem Analysis

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN2

/-- Stub for Premortem Analysis: two distinct constructors only. -/
inductive IN2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN2_is_defined : IN2Concept.base ≠ IN2Concept.transformed := by
  decide

end HummblFormalization.Base120.IN2
