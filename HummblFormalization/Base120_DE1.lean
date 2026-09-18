/-
# Base120 DE1: Root Cause Analysis (5 Whys)
-/
import Init

namespace HummblFormalization.Base120.DE1

/-- Formal representation of Root Cause Analysis (5 Whys) -/
inductive DE1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE1_is_defined : DE1Concept.base ≠ DE1Concept.transformed := by
  decide

end HummblFormalization.Base120.DE1
