/-
# Base120 SY14: Risk & Resilience Engineering

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY14

/-- Stub for Risk & Resilience Engineering: two distinct constructors only. -/
inductive SY14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY14_is_defined : SY14Concept.base ≠ SY14Concept.transformed := by
  decide

end HummblFormalization.Base120.SY14
