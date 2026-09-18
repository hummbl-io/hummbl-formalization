/-
# Base120 RE2: Feedback Loops
-/
import Init

namespace HummblFormalization.Base120.RE2

/-- Formal representation of Feedback Loops -/
inductive RE2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE2_is_defined : RE2Concept.base ≠ RE2Concept.transformed := by
  decide

end HummblFormalization.Base120.RE2
