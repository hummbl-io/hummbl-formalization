/-
# Base120 SY2: System Boundaries

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY2

/-- Stub for System Boundaries: two distinct constructors only. -/
inductive SY2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY2_is_defined : SY2Concept.base ≠ SY2Concept.transformed := by
  decide

end HummblFormalization.Base120.SY2
