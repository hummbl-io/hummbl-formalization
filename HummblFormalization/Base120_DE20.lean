/-
# Base120 DE20: Partition-and-Conquer
-/
import Init

namespace HummblFormalization.Base120.DE20

/-- Formal representation of Partition-and-Conquer -/
inductive DE20Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE20_is_defined : DE20Concept.base ≠ DE20Concept.transformed := by
  decide

end HummblFormalization.Base120.DE20
