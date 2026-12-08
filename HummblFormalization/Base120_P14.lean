/-
# Base120 P14: Reference Class Framing

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.P14

/-- Stub for Reference Class Framing: two distinct constructors only. -/
inductive P14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P14_is_defined : P14Concept.base ≠ P14Concept.transformed := by
  decide

end HummblFormalization.Base120.P14
