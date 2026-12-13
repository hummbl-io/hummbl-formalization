/-
# Base120 IN14: Second-Order Effects (Inverted)

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN14

/-- Stub for Second-Order Effects (Inverted): two distinct constructors only. -/
inductive IN14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN14_is_defined : IN14Concept.base ≠ IN14Concept.transformed := by
  decide

end HummblFormalization.Base120.IN14
