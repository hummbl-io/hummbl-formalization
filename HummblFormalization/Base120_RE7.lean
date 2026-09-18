/-
# Base120 RE7: Self-Referential Logic
-/
import Init

namespace HummblFormalization.Base120.RE7

/-- Formal representation of Self-Referential Logic -/
inductive RE7Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE7_is_defined : RE7Concept.base ≠ RE7Concept.transformed := by
  decide

end HummblFormalization.Base120.RE7
