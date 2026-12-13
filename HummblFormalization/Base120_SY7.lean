/-
# Base120 SY7: Path Dependence

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.SY7

/-- Stub for Path Dependence: two distinct constructors only. -/
inductive SY7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY7_is_defined : SY7Concept.base ≠ SY7Concept.transformed := by
  decide

end HummblFormalization.Base120.SY7
