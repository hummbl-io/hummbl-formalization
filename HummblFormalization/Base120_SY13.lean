/-
# Base120 SY13: Incentive Architecture

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY13

/-- Stub for Incentive Architecture: two distinct constructors only. -/
inductive SY13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY13_is_defined : SY13Concept.base ≠ SY13Concept.transformed := by
  decide

end HummblFormalization.Base120.SY13
