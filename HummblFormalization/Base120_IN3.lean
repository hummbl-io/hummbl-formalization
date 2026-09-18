/-
# Base120 IN3: Problem Reversal
-/
import Init

namespace HummblFormalization.Base120.IN3

/-- Formal representation of Problem Reversal -/
inductive IN3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN3_is_defined : IN3Concept.base ≠ IN3Concept.transformed := by
  decide

end HummblFormalization.Base120.IN3
