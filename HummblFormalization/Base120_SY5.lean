/-
# Base120 SY5: Systems Archetypes
-/
import Init

namespace HummblFormalization.Base120.SY5

/-- Formal representation of Systems Archetypes -/
inductive SY5Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY5_is_defined : SY5Concept.base ≠ SY5Concept.transformed := by
  decide

end HummblFormalization.Base120.SY5
