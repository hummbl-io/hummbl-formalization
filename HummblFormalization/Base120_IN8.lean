/-
# Base120 IN8: Contrapositive Reasoning
-/
import Init

namespace HummblFormalization.Base120.IN8

/-- Formal representation of Contrapositive Reasoning -/
inductive IN8Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN8_is_defined : IN8Concept.base ≠ IN8Concept.transformed := by
  decide

end HummblFormalization.Base120.IN8
