/-
# Base120 DE19: Critical Path Unwinding
-/
import Init

namespace HummblFormalization.Base120.DE19

/-- Formal representation of Critical Path Unwinding -/
inductive DE19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE19_is_defined : DE19Concept.base ≠ DE19Concept.transformed := by
  decide

end HummblFormalization.Base120.DE19
