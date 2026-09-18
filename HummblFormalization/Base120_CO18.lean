/-
# Base120 CO18: Knowledge Graphing
-/
import Init

namespace HummblFormalization.Base120.CO18

/-- Formal representation of Knowledge Graphing -/
inductive CO18Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO18_is_defined : CO18Concept.base ≠ CO18Concept.transformed := by
  decide

end HummblFormalization.Base120.CO18
