/-
# Base120 IN6: Inverse/Proof by Contradiction
-/
import Init

namespace HummblFormalization.Base120.IN6

/-- Formal representation of Inverse/Proof by Contradiction -/
inductive IN6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN6_is_defined : IN6Concept.base ≠ IN6Concept.transformed := by
  decide

end HummblFormalization.Base120.IN6
