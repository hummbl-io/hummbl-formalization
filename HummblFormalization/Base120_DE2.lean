/-
# Base120 DE2: Factorization
-/
import Init

namespace HummblFormalization.Base120.DE2

/-- Formal representation of Factorization -/
inductive DE2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE2_is_defined : DE2Concept.base ≠ DE2Concept.transformed := by
  decide

end HummblFormalization.Base120.DE2
