/-
# Base120 P20: Worldview Articulation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P20

/-- Stub for Worldview Articulation: two distinct constructors only. -/
inductive P20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P20_is_defined : P20Concept.base ≠ P20Concept.transformed := by
  decide

end HummblFormalization.Base120.P20
