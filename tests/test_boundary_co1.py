"""How much does merging guarantee? Test examples stay outside the admission ledger."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryCO1

open HummblFormalization.Base120.Semantics.CO1

-- One profitable merge does not imply a uniform guarantee, even a weak one.
example : Synergy gross [0] [1] ∧ ¬ Superadditive gross := by
  refine ⟨gross_has_synergy, ?_⟩
  intro h
  have bad := h [0, 1] [2] (by simp [Disjoint])
  exact absurd bad (by decide)

-- For the weak guarantee over all splits, the converse also holds.
-- Zero blocks and two empty blocks give opposite bounds on the empty value.
example (v : Coalition → Int) :
    (∀ bs, PairwiseDisjoint bs → blocksValue v bs ≤ v (merge bs)) ↔
      Superadditive v ∧ v [] = 0 := by
  constructor
  · intro allSplits
    constructor
    · intro a b hd
      have h := allSplits [a, b] (by simp [PairwiseDisjoint, hd])
      simpa [blocksValue, merge] using h
    · have lo := allSplits [] trivial
      have hi := allSplits [[], []] (by simp [PairwiseDisjoint, Disjoint])
      simp [blocksValue, merge] at lo hi
      omega
  · rintro ⟨hv, h0⟩
    exact integrate_all_best v hv h0

-- With a nonempty list of nonempty blocks, the empty value is irrelevant.
-- Each of the bs.length merges contributes at least one integer unit.
example (v : Coalition → Int) (hv : StrictlySuperadditive v)
    (b : Coalition) (bs : List Coalition) (hd : PairwiseDisjoint (b :: bs))
    (hne : ∀ c, c ∈ b :: bs → c ≠ []) :
    blocksValue v (b :: bs) + (bs.length : Int) ≤ v (merge (b :: bs)) := by
  induction bs generalizing b with
  | nil => simp [merge, blocksValue]
  | cons c cs ih =>
    obtain ⟨hsep, htail⟩ := hd
    have prior := ih c htail (fun d h => hne d (List.mem_cons_of_mem _ h))
    have dis : Disjoint b (merge (c :: cs)) := by
      intro x hx hm
      obtain ⟨d, hd', hx'⟩ := mem_merge hm
      exact hsep d hd' x hx hx'
    have rest : merge (c :: cs) ≠ [] := by
      have hc := hne c (by simp)
      cases c with
      | nil => exact absurd rfl hc
      | cons _ _ => simp [merge]
    have gain := hv b (merge (c :: cs)) (hne b (by simp)) rest dis
    rw [blocksValue, merge, List.length_cons]
    omega

-- Constant −1 attains the bound for every eligible list, despite v [] ≠ 0.
example : StrictlySuperadditive constNegOne ∧ constNegOne [] ≠ 0 ∧
    ∀ b bs, blocksValue constNegOne (b :: bs) + (bs.length : Int) =
      constNegOne (merge (b :: bs)) := by
  refine ⟨?_, by decide, ?_⟩
  · intro _ _ _ _ _
    show (-1 : Int) + (-1 : Int) < -1
    decide
  · intro b bs
    induction bs generalizing b with
    | nil => simp [blocksValue, constNegOne]
    | cons c cs ih =>
      have prior := ih c
      rw [blocksValue, List.length_cons]
      simp only [constNegOne] at prior ⊢
      omega

end BoundaryCO1
"""


class CO1Boundaries(BoundaryProofs):
    model = "CO1"

    def test_live_proofs(self):
        self.check_lean(PROBES)
