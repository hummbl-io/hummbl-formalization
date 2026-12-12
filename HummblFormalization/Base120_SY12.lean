/-
# Base120 SY12: Protocol/Interface Standards

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY12

/-- Stub for Protocol/Interface Standards: two distinct constructors only. -/
inductive SY12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY12_is_defined : SY12Concept.base ≠ SY12Concept.transformed := by
  decide

end HummblFormalization.Base120.SY12
