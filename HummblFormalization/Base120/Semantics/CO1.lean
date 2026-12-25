import Init

/-!
# Base120 CO1 Semantics — Synergy Principle

Deepened formal semantics for Base120 **CO1 (Synergy Principle)** following
`docs/protocols/BASE120_DEEPENING_PROTOCOL.md` (sitting beside the untouched
breadth-wave stub `HummblFormalization/Base120_CO1.lean`, linked via
`parent_ids: ["base120-co1-defined"]`).

## Binding (Point 1)

* **Public definition** (Base120 registry v1.0.0, <https://hummbl-base120.pages.dev/>,
  checked 2026-12-23): *"Design combinations where integrated value exceeds sum
  of parts."*
* **Source hashes** (`hummbl-io/base120` commit `98a8c99`):
  - `Base120_Canonical_Model_Registry.yaml` — git blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
  - `base120/operators/co/co1.py` — git blob `355db8b3c938756e1a0ce7fce62aef431afa0f09`
* **Operator reading:** keeps a combination when integrated value strictly
  exceeds standalone sum (`Synergy`, step 4), drops it when integration cost
  erases the gain (step 5), warns against coordination overhead (pitfall 1) and
  omitted integration cost (pitfall 2), and evaluates multi-way combinations
  rather than pairs alone (step 2).

## Main results (Points 2–5)

* **Carrier:** `Coalition := List Nat`, value function `v : Coalition → Int`,
  `Disjoint`, `Superadditive`, `Synergy`, `merge`, `blocksValue`,
  `PairwiseDisjoint`.
* **Success theorem (general):** `integrate_all_best` — under `Superadditive v`
  and `v [] = 0`, integrating all blocks of any pairwise-disjoint split yields
  at least the sum of standalone block values.
* **Needed-hypothesis witnesses:**
  - `empty_zero_needed` (concrete witness): `constNegOne` is `Superadditive`,
    yet dropping `v [] = 0` breaks `integrate_all_best` on the empty split `[]`
    (`-1 < 0`).
  - `split_beats_merge` (concrete two-part worked example): dropping
    `Superadditive` (`overhead`) makes keeping `[0]` and `[1]` apart strictly
    better than merging them (`1 < 2`).
* **Limits & pitfalls:**
  - `additive_no_synergy` (general theorem): no additive valuation ever
    satisfies `Synergy`.
  - `net_has_no_synergy` (concrete two-part worked example): adding an
    integration cost of 2 eliminates gross synergy between `[0]` and `[1]`.
  - `pairwise_synergy_not_enough` (concrete three-part worked example): every
    pair among `{0, 1, 2}` has `Synergy` under `gross`, yet merging all three
    is strictly worse than `[[0, 1], [2]]` (`3 < 4`).

## What this is NOT (Points 6 & 8)

* Uses `List Nat` rather than finite sets (`Finset`), so duplicate elements inside
  a single coalition are not deduplicated.
* `net_has_no_synergy`, `split_beats_merge`, `pairwise_synergy_not_enough`, and
  `empty_zero_needed` are concrete worked finite examples, not general theorems
  about arbitrary cost functions or overhead models.
* Does not model dynamic synergy discovery, stochastic payoffs, or resource
  constraints.
* **No benefit claim:** these theorems characterize one formal reading of CO1;
  they make no empirical claim that applying CO1 improves decisions.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.Base120.Semantics.CO1

abbrev Coalition := List Nat

def Disjoint (A B : Coalition) : Prop := ∀ x, x ∈ A → x ∉ B

def Superadditive (v : Coalition → Int) : Prop :=
  ∀ A B, Disjoint A B → v A + v B ≤ v (A ++ B)

/-- The operator's keep-test: disjoint coalitions whose combined value strictly
    exceeds the sum of their standalone values. -/
def Synergy (v : Coalition → Int) (A B : Coalition) : Prop :=
  Disjoint A B ∧ v A + v B < v (A ++ B)

/-- Additive valuation: each part contributes a fixed standalone weight. -/
def additive (w : Nat → Int) : Coalition → Int
  | [] => 0
  | x :: xs => w x + additive w xs

theorem additive_append (w : Nat → Int) (A B : Coalition) :
    additive w (A ++ B) = additive w A + additive w B := by
  induction A with
  | nil => simp [additive]
  | cons x xs ih => simp [additive, ih, Int.add_assoc]

/-- General limit (pitfall 1): additive valuations never satisfy `Synergy`. -/
theorem additive_no_synergy (w : Nat → Int) (A B : Coalition) :
    ¬ Synergy (additive w) A B := by
  intro ⟨_, h⟩
  rw [additive_append] at h
  exact Int.lt_irrefl _ h

def merge : List Coalition → Coalition
  | [] => []
  | b :: bs => b ++ merge bs

def blocksValue (v : Coalition → Int) : List Coalition → Int
  | [] => 0
  | b :: bs => v b + blocksValue v bs

def PairwiseDisjoint : List Coalition → Prop
  | [] => True
  | b :: bs => (∀ c, c ∈ bs → Disjoint b c) ∧ PairwiseDisjoint bs

theorem mem_merge {x : Nat} {bs : List Coalition} (h : x ∈ merge bs) :
    ∃ c, c ∈ bs ∧ x ∈ c := by
  induction bs with
  | nil => simp [merge] at h
  | cons b bs ih =>
    simp only [merge, List.mem_append] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨c, hc, hx⟩ := ih h
      exact ⟨c, by simp [hc], hx⟩

/-- Success theorem (general): under `Superadditive v` and `v [] = 0`,
    integrating every block of a pairwise-disjoint split yields at least the
    sum of the standalone blocks. -/
theorem integrate_all_best (v : Coalition → Int) (hv : Superadditive v) (h0 : v [] = 0)
    (bs : List Coalition) (h : PairwiseDisjoint bs) :
    blocksValue v bs ≤ v (merge bs) := by
  induction bs with
  | nil => simp [blocksValue, merge, h0]
  | cons b bs ih =>
    have ⟨hb, hbs⟩ : (∀ c, c ∈ bs → Disjoint b c) ∧ PairwiseDisjoint bs := h
    have hih := ih hbs
    have hd : Disjoint b (merge bs) := by
      intro x hx hxm
      obtain ⟨c, hc, hxc⟩ := mem_merge hxm
      exact hb c hc x hx hxc
    have h1 : v b + blocksValue v bs ≤ v b + v (merge bs) := Int.add_le_add_left hih _
    have h2 := hv b (merge bs) hd
    simp only [blocksValue, merge]
    exact Int.le_trans h1 h2

/-- Constant valuation `-1` witnessing that `v [] = 0` cannot be dropped from
    `integrate_all_best`. -/
def constNegOne : Coalition → Int := fun _ => -1

/-- Needed-hypothesis witness (Point 5): `constNegOne` is `Superadditive`, yet
    violates `v [] = 0` and fails `blocksValue v [] ≤ v (merge [])`. -/
theorem empty_zero_needed :
    Superadditive constNegOne ∧
      constNegOne (merge []) < blocksValue constNegOne [] := by
  refine ⟨?_, by decide⟩
  intro _ _ _
  show (-1 : Int) + (-1 : Int) ≤ -1
  decide

theorem disjoint_singletons {a b : Nat} (h : a ≠ b) : Disjoint [a] [b] := by
  intro x hx hxb
  rw [List.mem_singleton] at hx hxb
  subst hx
  exact h hxb

/-- Concrete worked example valuation: 1 part worth 1, 2+ parts worth 3. -/
def gross (S : Coalition) : Int := if S.length ≥ 2 then 3 else S.length

/-- Concrete worked example: `gross` minus integration cost 2 for combined units. -/
def net (S : Coalition) : Int := gross S - (if S.length ≥ 2 then 2 else 0)

theorem gross_has_synergy : Synergy gross [0] [1] :=
  ⟨disjoint_singletons (by decide), by decide⟩

/-- Concrete two-part worked example (pitfall 2): an integration cost of 2
    erases gross synergy between `[0]` and `[1]`. -/
theorem net_has_no_synergy : ¬ Synergy net [0] [1] := by
  intro ⟨_, h⟩
  exact absurd h (by decide)

/-- Concrete worked example with coordination overhead: 2+ parts worth 1. -/
def overhead (S : Coalition) : Int := if S.length ≥ 2 then 1 else S.length

/-- Needed-hypothesis witness & concrete two-part worked example (pitfall 1):
    without `Superadditive`, keeping `[0]` and `[1]` separate strictly beats
    merging them. -/
theorem split_beats_merge :
    ¬ Superadditive overhead ∧
      overhead (merge [[0], [1]]) < blocksValue overhead [[0], [1]] := by
  refine ⟨?_, by decide⟩
  intro hsup
  have h := hsup [0] [1] (disjoint_singletons (by decide))
  exact absurd h (by decide)

/-- Concrete three-part worked example (step 2): every pair of singletons passes
    `Synergy gross`, yet merging all three is strictly worse than `[[0, 1], [2]]`. -/
theorem pairwise_synergy_not_enough :
    Synergy gross [0] [1] ∧ Synergy gross [0] [2] ∧ Synergy gross [1] [2] ∧
      gross (merge [[0, 1], [2]]) < blocksValue gross [[0, 1], [2]] :=
  ⟨⟨disjoint_singletons (by decide), by decide⟩,
   ⟨disjoint_singletons (by decide), by decide⟩,
   ⟨disjoint_singletons (by decide), by decide⟩,
   by decide⟩

end HummblFormalization.Base120.Semantics.CO1
