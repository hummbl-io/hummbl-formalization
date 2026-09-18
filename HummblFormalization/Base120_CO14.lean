/-
# Base120 CO14: Platformization
-/
import Init

namespace HummblFormalization.Base120.CO14

/-- Formal representation of Platformization -/
inductive CO14Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO14_is_defined : CO14Concept.base ≠ CO14Concept.transformed := by
  decide

end HummblFormalization.Base120.CO14
