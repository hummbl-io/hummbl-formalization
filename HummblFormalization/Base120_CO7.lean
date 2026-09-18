/-
# Base120 CO7: Network Effects
-/
import Init

namespace HummblFormalization.Base120.CO7

/-- Formal representation of Network Effects -/
inductive CO7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO7_is_defined : CO7Concept.base ≠ CO7Concept.transformed := by
  decide

end HummblFormalization.Base120.CO7
