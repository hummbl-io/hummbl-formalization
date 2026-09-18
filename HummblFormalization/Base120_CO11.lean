/-
# Base120 CO11: Pattern Composition (Tiling)
-/
import Init

namespace HummblFormalization.Base120.CO11

/-- Formal representation of Pattern Composition (Tiling) -/
inductive CO11Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO11_is_defined : CO11Concept.base ≠ CO11Concept.transformed := by
  decide

end HummblFormalization.Base120.CO11
