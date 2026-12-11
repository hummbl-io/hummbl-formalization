/-
# Base120 SY15: Multi-Scale Alignment

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY15

/-- Stub for Multi-Scale Alignment: two distinct constructors only. -/
inductive SY15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY15_is_defined : SY15Concept.base ≠ SY15Concept.transformed := by
  decide

end HummblFormalization.Base120.SY15
