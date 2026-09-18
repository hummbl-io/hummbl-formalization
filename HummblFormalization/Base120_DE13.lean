/-
# Base120 DE13: Failure Mode Analysis (FMEA)
-/
import Init

namespace HummblFormalization.Base120.DE13

/-- Formal representation of Failure Mode Analysis (FMEA) -/
inductive DE13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE13_is_defined : DE13Concept.base ≠ DE13Concept.transformed := by
  decide

end HummblFormalization.Base120.DE13
