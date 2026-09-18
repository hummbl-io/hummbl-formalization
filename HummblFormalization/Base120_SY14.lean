/-
# Base120 SY14: Risk & Resilience Engineering
-/
import Init

namespace HummblFormalization.Base120.SY14

/-- Formal representation of Risk & Resilience Engineering -/
inductive SY14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY14_is_defined : SY14Concept.base ≠ SY14Concept.transformed := by
  decide

end HummblFormalization.Base120.SY14
