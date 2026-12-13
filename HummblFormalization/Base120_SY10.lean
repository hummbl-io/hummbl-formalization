/-
# Base120 SY10: Causal Loop Diagrams

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY10

/-- Stub for Causal Loop Diagrams: two distinct constructors only. -/
inductive SY10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY10_is_defined : SY10Concept.base ≠ SY10Concept.transformed := by
  decide

end HummblFormalization.Base120.SY10
