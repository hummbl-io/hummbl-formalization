/-
# Base120 DE3: Modularization
-/
import Init

namespace HummblFormalization.Base120.DE3

/-- Formal representation of Modularization -/
inductive DE3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE3_is_defined : DE3Concept.base ≠ DE3Concept.transformed := by
  decide

end HummblFormalization.Base120.DE3
