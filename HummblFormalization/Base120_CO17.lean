/-
# Base120 CO17: Orchestration vs Choreography
-/
import Init

namespace HummblFormalization.Base120.CO17

/-- Formal representation of Orchestration vs Choreography -/
inductive CO17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO17_is_defined : CO17Concept.base ≠ CO17Concept.transformed := by
  decide

end HummblFormalization.Base120.CO17
