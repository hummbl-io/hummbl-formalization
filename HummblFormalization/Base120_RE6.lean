/-
# Base120 RE6: Recursive Framing
-/
import Init

namespace HummblFormalization.Base120.RE6

/-- Formal representation of Recursive Framing -/
inductive RE6Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE6_is_defined : RE6Concept.base ≠ RE6Concept.transformed := by
  decide

end HummblFormalization.Base120.RE6
