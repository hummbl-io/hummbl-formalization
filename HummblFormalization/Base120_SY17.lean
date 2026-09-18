/-
# Base120 SY17: Policy Feedbacks
-/
import Init

namespace HummblFormalization.Base120.SY17

/-- Formal representation of Policy Feedbacks -/
inductive SY17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY17_is_defined : SY17Concept.base ≠ SY17Concept.transformed := by
  decide

end HummblFormalization.Base120.SY17
