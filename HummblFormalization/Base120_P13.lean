/-
# Base120 P13: Spatial Framing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P13

/-- Stub for Spatial Framing: two distinct constructors only. -/
inductive P13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P13_is_defined : P13Concept.base ≠ P13Concept.transformed := by
  decide

end HummblFormalization.Base120.P13
