/-
# Base120 IN18: Kill-Criteria & Stop Rules

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.IN18

/-- Stub for Kill-Criteria & Stop Rules: two distinct constructors only. -/
inductive IN18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN18_is_defined : IN18Concept.base ≠ IN18Concept.transformed := by
  decide

end HummblFormalization.Base120.IN18
