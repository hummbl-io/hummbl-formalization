/-
# Base120 RE17: Versioning & Diff

Scope: stub. Proves only that the two constructors are distinct; it does not
model the named principle.
-/
import Init

namespace HummblFormalization.Base120.RE17

/-- Stub for Versioning & Diff: two distinct constructors only. -/
inductive RE17Concept where
  | base
  | transformed
  deriving DecidableEq

theorem RE17_is_defined : RE17Concept.base ≠ RE17Concept.transformed := by
  decide

end HummblFormalization.Base120.RE17
