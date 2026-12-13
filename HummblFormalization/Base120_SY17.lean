/-
# Base120 SY17: Policy Feedbacks

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY17

/-- Stub for Policy Feedbacks: two distinct constructors only. -/
inductive SY17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY17_is_defined : SY17Concept.base ≠ SY17Concept.transformed := by
  decide

end HummblFormalization.Base120.SY17
