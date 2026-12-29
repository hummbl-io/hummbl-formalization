"""Check RE10 beyond the frozen statements against the actual module source."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryRE10

open HummblFormalization.Base120.Semantics.RE10

-- The matched paths start together. From cycle two onward the excess
-- grows by at least the first premium each cycle.
example (seed rate n : Nat) (hn : 1 ≤ n) :
    seed * rate * rate ≤ (reinvest seed rate n - seed) * rate := by
  cases n with
  | zero => omega
  | succ n =>
    apply Nat.mul_le_mul_right
    have hs := seed_le_reinvest seed rate n
    have hm := Nat.mul_le_mul_right rate hs
    rw [reinvest]
    omega

example : reinvest 1 1 4 = 16 ∧ linear 1 1 4 = 5 := by decide

end BoundaryRE10
"""


class RE10Boundaries(BoundaryProofs):
    model = "RE10"

    def test_live_proofs(self):
        self.check_lean(PROBES)
