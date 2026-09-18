/-
# Base120 IN18: Kill-Criteria & Stop Rules
-/
import Init

namespace HummblFormalization.Base120.IN18

/-- Formal representation of Kill-Criteria & Stop Rules -/
inductive IN18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN18_is_defined : IN18Concept.base ≠ IN18Concept.transformed := by
  decide

end HummblFormalization.Base120.IN18
