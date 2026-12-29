"""Which conclusions allow reverse contraposition? Test examples stay outside the admission ledger."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryIN8

open HummblFormalization.Base120.Semantics.IN8
open HummblFormalization.Logic
open HummblFormalization.Logic.Theorems (neg hyp double_neg_intro triple_neg_elim)

-- Fix q. Quantifying over p matters in the forward implication.
private theorem reverse_iff_stable (q : Formula) :
    (∀ p, Derivation [] (.imp (.imp (neg q) (neg p)) (.imp p q))) ↔
      Derivation [] (.imp (neg (neg q)) q) := by
  constructor
  · intro h
    exact .modusPonens (h (neg (neg q))) (double_neg_intro (neg q))
  · intro stable p
    have bridge : Derivation [] (.imp (.imp (neg (neg q)) q)
        (.imp (.imp (neg q) (neg p)) (.imp p q))) :=
      .impIntro (.impIntro (.impIntro
        (.modusPonens (hyp (φ := .imp (neg (neg q)) q) (by simp))
          (.impIntro
            (.modusPonens
              (.modusPonens (hyp (φ := .imp (neg q) (neg p)) (by simp))
                (hyp (φ := neg q) (by simp)))
              (hyp (φ := p) (by simp)))))))
    exact .modusPonens bridge stable

-- All negative conclusions work constructively.
example (p r : Formula) :
    Derivation [] (.imp (.imp (neg (neg r)) (neg p)) (.imp p (neg r))) :=
  (reverse_iff_stable (neg r)).mpr (triple_neg_elim r) p

-- The IN6 witness obstructs the same rule for an atom.
example : ¬ ∀ p, Derivation []
    (.imp (.imp (neg (.atom 0)) (neg p)) (.imp p (.atom 0))) :=
  fun h => in6_reductio_not_derivable ((reverse_iff_stable (.atom 0)).mp h)

-- The admitted statement compares bounds. Check the exact table separately.
example :
    0 < table true true + table true false ∧
    0 < table true false + table false false ∧
    9 * (table true true + table true false) = 10 * table true true ∧
    11 * table false false = table true false + table false false := by
  decide

-- Counts (9m, m, 0, 1) keep P(B|A) at 9/10 with P(¬A|¬B) below 1/m.
-- Cross-multiply only with positive denominators.
example (m : Nat) (hm : 0 < m) :
    let both := 9 * m
    let onlyA := m
    let neither := 1
    0 < both + onlyA ∧ 0 < onlyA + neither ∧
      9 * (both + onlyA) = 10 * both ∧
      m * neither < onlyA + neither := by
  dsimp only
  omega

end BoundaryIN8
"""


class IN8Boundaries(BoundaryProofs):
    model = "IN8"
    dependencies = (
        "Logic",
        "Logic/PeirceUnderivable",
        "Logic/MinimalLogic",
        "Logic/IntuitionisticTheorems",
    )

    def test_live_proofs(self):
        self.check_lean(PROBES)
