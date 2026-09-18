/-
# Base120 CO5: Emergence
-/
import Init

namespace HummblFormalization.Base120.CO5

/-- Formal representation of Emergence -/
inductive CO5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO5_is_defined : CO5Concept.base ≠ CO5Concept.transformed := by
  decide

end HummblFormalization.Base120.CO5
