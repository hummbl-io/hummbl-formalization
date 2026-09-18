/-
# Base120 DE16: Hypothesis Disaggregation
-/
import Init

namespace HummblFormalization.Base120.DE16

/-- Formal representation of Hypothesis Disaggregation -/
inductive DE16Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE16_is_defined : DE16Concept.base ≠ DE16Concept.transformed := by
  decide

end HummblFormalization.Base120.DE16
