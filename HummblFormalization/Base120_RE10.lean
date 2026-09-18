/-
# Base120 RE10: Compounding Cycles
-/
import Init

namespace HummblFormalization.Base120.RE10

/-- Formal representation of Compounding Cycles -/
inductive RE10Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE10_is_defined : RE10Concept.base ≠ RE10Concept.transformed := by
  decide

end HummblFormalization.Base120.RE10
