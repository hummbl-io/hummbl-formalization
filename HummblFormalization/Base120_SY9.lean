/-
# Base120 SY9: Phase Transitions & Tipping Points
-/
import Init

namespace HummblFormalization.Base120.SY9

/-- Formal representation of Phase Transitions & Tipping Points -/
inductive SY9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem SY9_is_defined : SY9Concept.base ≠ SY9Concept.transformed := by
  decide

end HummblFormalization.Base120.SY9
