/-
# Base120 P18: Boundary Object Selection

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P18

/-- Stub for Boundary Object Selection: two distinct constructors only. -/
inductive P18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P18_is_defined : P18Concept.base ≠ P18Concept.transformed := by
  decide

end HummblFormalization.Base120.P18
