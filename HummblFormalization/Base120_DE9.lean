/-
# Base120 DE9: Signal Separation

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.DE9

/-- Stub for Signal Separation: two distinct constructors only. -/
inductive DE9Concept where
  | base
  | transformed
  deriving DecidableEq

theorem DE9_is_defined : DE9Concept.base ≠ DE9Concept.transformed := by
  decide

end HummblFormalization.Base120.DE9
