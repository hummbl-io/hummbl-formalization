/-
# Base120 IN5: Negative Space Framing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN5

/-- Stub for Negative Space Framing: two distinct constructors only. -/
inductive IN5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN5_is_defined : IN5Concept.base ≠ IN5Concept.transformed := by
  decide

end HummblFormalization.Base120.IN5
