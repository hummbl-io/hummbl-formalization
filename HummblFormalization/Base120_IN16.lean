/-
# Base120 IN16: Inverse Optimization

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN16

/-- Stub for Inverse Optimization: two distinct constructors only. -/
inductive IN16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN16_is_defined : IN16Concept.base ≠ IN16Concept.transformed := by
  decide

end HummblFormalization.Base120.IN16
