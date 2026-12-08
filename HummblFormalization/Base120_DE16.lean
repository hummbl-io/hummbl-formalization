/-
# Base120 DE16: Hypothesis Disaggregation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE16

/-- Stub for Hypothesis Disaggregation: two distinct constructors only. -/
inductive DE16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE16_is_defined : DE16Concept.base ≠ DE16Concept.transformed := by
  decide

end HummblFormalization.Base120.DE16
