/-
# Base120 CO3: Functional Composition
-/
import Init

namespace HummblFormalization.Base120.CO3

/-- Formal representation of Functional Composition -/
inductive CO3Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO3_is_defined : CO3Concept.base ≠ CO3Concept.transformed := by
  decide

end HummblFormalization.Base120.CO3
