/-
# Base120 P4: Lens Shifting

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P4

/-- Stub for Lens Shifting: two distinct constructors only. -/
inductive P4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P4_is_defined : P4Concept.base ≠ P4Concept.transformed := by
  decide

end HummblFormalization.Base120.P4
