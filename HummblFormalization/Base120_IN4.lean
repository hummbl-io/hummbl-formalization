/-
# Base120 IN4: Contra-Logic
-/
import Init

namespace HummblFormalization.Base120.IN4

/-- Formal representation of Contra-Logic -/
inductive IN4Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN4_is_defined : IN4Concept.base ≠ IN4Concept.transformed := by
  decide

end HummblFormalization.Base120.IN4
