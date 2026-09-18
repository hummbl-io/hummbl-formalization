/-
# Base120 IN2: Premortem Analysis
-/
import Init

namespace HummblFormalization.Base120.IN2

/-- Formal representation of Premortem Analysis -/
inductive IN2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN2_is_defined : IN2Concept.base ≠ IN2Concept.transformed := by
  decide

end HummblFormalization.Base120.IN2
