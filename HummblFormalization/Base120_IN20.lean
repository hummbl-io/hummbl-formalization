/-
# Base120 IN20: Antigoals & Anti-Patterns Catalog
-/
import Init

namespace HummblFormalization.Base120.IN20

/-- Formal representation of Antigoals & Anti-Patterns Catalog -/
inductive IN20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN20_is_defined : IN20Concept.base ≠ IN20Concept.transformed := by
  decide

end HummblFormalization.Base120.IN20
