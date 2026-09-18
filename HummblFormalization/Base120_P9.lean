/-
# Base120 P9: Cultural Lens Shifting
-/
import Init

namespace HummblFormalization.Base120.P9

/-- Formal representation of Cultural Lens Shifting -/
inductive P9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P9_is_defined : P9Concept.base ≠ P9Concept.transformed := by
  decide

end HummblFormalization.Base120.P9
