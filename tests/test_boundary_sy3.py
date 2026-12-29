"""Check SY3 beyond the frozen statements against the actual module source."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundarySY3

open HummblFormalization.Base120.Semantics.SY3

-- The exact opening stock needed for a schedule need not equal
-- the final cumulative deficit. In this schedule that deficit is zero.
example (s n : Nat) : Feasible s (late n) ↔ n ≤ s := by
  simp [Feasible, late, nextStock]

-- A later supply leaves the earlier shortfall in the requested total.
example :
    requested [⟨1, 4⟩, ⟨6, 2⟩] = 6 ∧
    drained 0 [⟨1, 4⟩, ⟨6, 2⟩] = 3 ∧
    stock 0 [⟨1, 4⟩, ⟨6, 2⟩] = 4 := by decide

end BoundarySY3
"""


class SY3Boundaries(BoundaryProofs):
    model = "SY3"

    def test_live_proofs(self):
        self.check_lean(PROBES)
