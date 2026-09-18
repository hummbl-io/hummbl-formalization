/-
# Base120 DE6: Taxonomy/Classification
-/
import Init

namespace HummblFormalization.Base120.DE6

/-- Formal representation of Taxonomy/Classification -/
inductive DE6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE6_is_defined : DE6Concept.base ≠ DE6Concept.transformed := by
  decide

end HummblFormalization.Base120.DE6
