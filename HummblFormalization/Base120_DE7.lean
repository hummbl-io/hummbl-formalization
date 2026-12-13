/-
# Base120 DE7: Pareto Decomposition (80/20)

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE7

/-- Stub for Pareto Decomposition (80/20): two distinct constructors only. -/
inductive DE7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE7_is_defined : DE7Concept.base ≠ DE7Concept.transformed := by
  decide

end HummblFormalization.Base120.DE7
