/-
# Base120 SY3: Stocks & Flows
-/
import Init

namespace HummblFormalization.Base120.SY3

/-- Formal representation of Stocks & Flows -/
inductive SY3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY3_is_defined : SY3Concept.base ≠ SY3Concept.transformed := by
  decide

end HummblFormalization.Base120.SY3
