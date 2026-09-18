/-
# Base120 IN1: Subtractive Thinking
-/
import Init

namespace HummblFormalization.Base120.IN1

/-- Formal representation of Subtractive Thinking -/
inductive IN1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem IN1_is_defined : IN1Concept.base ≠ IN1Concept.transformed := by
  decide

end HummblFormalization.Base120.IN1
