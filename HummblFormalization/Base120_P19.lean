/-
# Base120 P19: Sensemaking Canvases
-/
import Init

namespace HummblFormalization.Base120.P19

/-- Formal representation of Sensemaking Canvases -/
inductive P19Concept where
  | base
  | transformed
  deriving DecidableEq

theorem P19_is_defined : P19Concept.base ≠ P19Concept.transformed := by
  decide

end HummblFormalization.Base120.P19
