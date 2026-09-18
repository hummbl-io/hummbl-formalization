/-
# Base120 CO13: Cross-Domain Analogy
-/
import Init

namespace HummblFormalization.Base120.CO13

/-- Formal representation of Cross-Domain Analogy -/
inductive CO13Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO13_is_defined : CO13Concept.base ≠ CO13Concept.transformed := by
  decide

end HummblFormalization.Base120.CO13
