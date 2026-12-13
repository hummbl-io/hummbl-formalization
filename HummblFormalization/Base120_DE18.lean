/-
# Base120 DE18: Scenario Decomposition

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE18

/-- Stub for Scenario Decomposition: two distinct constructors only. -/
inductive DE18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE18_is_defined : DE18Concept.base ≠ DE18Concept.transformed := by
  decide

end HummblFormalization.Base120.DE18
