/-
# Base120 RE12: Bayesian Updating in Practice

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE12

/-- Stub for Bayesian Updating in Practice: two distinct constructors only. -/
inductive RE12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE12_is_defined : RE12Concept.base ≠ RE12Concept.transformed := by
  decide

end HummblFormalization.Base120.RE12
