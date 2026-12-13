/-
# Base120 P17: Frame Control & Reframing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P17

/-- Stub for Frame Control & Reframing: two distinct constructors only. -/
inductive P17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P17_is_defined : P17Concept.base ≠ P17Concept.transformed := by
  decide

end HummblFormalization.Base120.P17
