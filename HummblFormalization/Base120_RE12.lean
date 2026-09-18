/-
# Base120 RE12: Bayesian Updating in Practice
-/
import Init

namespace HummblFormalization.Base120.RE12

/-- Formal representation of Bayesian Updating in Practice -/
inductive RE12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE12_is_defined : RE12Concept.base ≠ RE12Concept.transformed := by
  decide

end HummblFormalization.Base120.RE12
