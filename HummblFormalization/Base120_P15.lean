/-
# Base120 P15: Assumption Surfacing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P15

/-- Stub for Assumption Surfacing: two distinct constructors only. -/
inductive P15Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P15_is_defined : P15Concept.base ≠ P15Concept.transformed := by
  decide

end HummblFormalization.Base120.P15
