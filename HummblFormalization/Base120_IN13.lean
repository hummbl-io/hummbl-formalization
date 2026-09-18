/-
# Base120 IN13: Opportunity Cost Focus
-/
import Init

namespace HummblFormalization.Base120.IN13

/-- Formal representation of Opportunity Cost Focus -/
inductive IN13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN13_is_defined : IN13Concept.base ≠ IN13Concept.transformed := by
  decide

end HummblFormalization.Base120.IN13
