/-
# Base120 IN3: Problem Reversal

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN3

/-- Stub for Problem Reversal: two distinct constructors only. -/
inductive IN3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN3_is_defined : IN3Concept.base ≠ IN3Concept.transformed := by
  decide

end HummblFormalization.Base120.IN3
