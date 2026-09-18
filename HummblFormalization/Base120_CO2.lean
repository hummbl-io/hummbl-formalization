/-
# Base120 CO2: Chunking
-/
import Init

namespace HummblFormalization.Base120.CO2

/-- Formal representation of Chunking -/
inductive CO2Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO2_is_defined : CO2Concept.base ≠ CO2Concept.transformed := by
  decide

end HummblFormalization.Base120.CO2
