/-
# Base120 IN12: Failure First Design
-/
import Init

namespace HummblFormalization.Base120.IN12

/-- Formal representation of Failure First Design -/
inductive IN12Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN12_is_defined : IN12Concept.base ≠ IN12Concept.transformed := by
  decide

end HummblFormalization.Base120.IN12
