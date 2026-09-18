/-
# Base120 DE5: Dimensional Reduction
-/
import Init

namespace HummblFormalization.Base120.DE5

/-- Formal representation of Dimensional Reduction -/
inductive DE5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE5_is_defined : DE5Concept.base ≠ DE5Concept.transformed := by
  decide

end HummblFormalization.Base120.DE5
