/-
# Base120 CO6: Gestalt Integration
-/
import Init

namespace HummblFormalization.Base120.CO6

/-- Formal representation of Gestalt Integration -/
inductive CO6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO6_is_defined : CO6Concept.base ≠ CO6Concept.transformed := by
  decide

end HummblFormalization.Base120.CO6
