import Init

/-!
# Base120 SY7 Semantics — Path Dependence (Threshold Adoption Model)

Deepened formal semantics for Base120 **SY7 (Path Dependence)** following
`docs/protocols/BASE120_DEEPENING_PROTOCOL.md` (sitting beside the untouched
breadth-wave stub `HummblFormalization/Base120_SY7.lean`, linked via
`parent_ids: ["base120-sy7-defined"]`). Closes the single-adopter lock-in gap
recorded in `docs/research/2026-12-23-base120-model-semantics-prior-art.md`
Section 4 by generalizing lock-in to an arbitrary positive lead threshold `k`.

## Binding (Point 1)

* **Public definition** (Base120 registry v1.0.0, <https://hummbl-base120.pages.dev/>,
  checked 2026-12-23): *"Acknowledge how early decisions constrain future
  options through accumulated consequences."*
* **Source hashes** (`hummbl-io/base120` commit `98a8c99`):
  - `Base120_Canonical_Model_Registry.yaml` — git blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
  - `base120/operators/sy/sy7.py` — git blob `c89178a94f200e4b6b3e4b2f0e7708025b7672fd`
* **Operator reading:** traces which early choices narrow later options
  (step 2), identifies irreversible lock-in once accumulated advantage passes a
  threshold (step 3), and contrasts path-dependent outcomes against
  order-independent constant returns to avoid mistaking historical lock-in for
  a natural constraint (pitfall 1).

## Main results (Points 2–5)

* **Carrier:** deterministic threshold adoption process (`choose k`, `step k`,
  `run k`) parameterized by `increasing : Bool` and lead threshold `k : Nat`
  (including zero). Only positive thresholds with increasing returns can
  override a preference. A lead of exactly `k` suffices.
* **Success theorem (general):** `lock_in_threshold` — under `increasing = true`
  with `k ≥ 1`, once A leads B by at least `k` (`b + k ≤ a`), every subsequent
  adopter chooses A regardless of its preference (`run true k ps (a, b) = (a + ps.length, b)`).
* **Needed-hypothesis witnesses (Point 5):**
  - `zero_threshold_no_lock_in` (concrete witness): dropping `0 < k` (`k = 0`)
    disables threshold lock-in even though `0 + 0 ≤ 0` (`run true 0 [false] (0, 0) = (0, 1)`).
  - `no_lock_in_below_threshold` (general): when strictly below threshold
    (`a < b + k ∧ b < a + k`), the next adopter follows its own preference —
    nothing locks in before the lead reaches `k`.
  - `below_threshold_still_reversible` (concrete worked example, `k = 2`):
    a lead of 1 (`(1, 0)`) does NOT lock in; two B-preferring arrivals reverse
    the lead to `(1, 2)`.
  - `constant_returns_order_independent` (general theorem) and
    `constant_returns_escapes_locked_state` (concrete witness from locked state
    `(2, 0)`): dropping `increasing = true` eliminates lock-in even from a
    state satisfying `b + k ≤ a`, and makes final counts permutation-invariant.
* **Limits & pitfalls (concrete worked examples for threshold `k = 2`):**
  - `threshold_path_dependence`: the same five adopters (two preferring A,
    three preferring B) lock into `(5, 0)` in one arrival order and `(0, 5)` in
    another under threshold `k = 2`.
  - `locks_into_minority_preference`: under `orderA`, A wins all five adoptions
    despite a 3-to-2 majority preferring B.
  - `constant_returns_same`: under constant returns (`increasing = false`),
    both orders yield the exact preference split `(2, 3)`.

## What this is NOT (Points 6 & 8)

* Deterministic simplification of Arthur (1989)'s stochastic Polya-urn adoption
  model; probabilities, arrival distributions, and utility heterogeneity are
  not modelled.
* Unformalized `sy7.py` operator steps and pitfalls: step 4 and pitfall 2
  (distinguishing real from perceived constraints), pitfall 3 (ignoring
  irreversible consequences), and step 5 / pitfall 4 (designing interventions
  and expansion strategies to widen a constrained option space).
* Majority preference stands in for efficiency only inside this toy carrier;
  nothing here is empirical evidence that any real-world market locked in.
* `zero_threshold_no_lock_in`, `constant_returns_escapes_locked_state`,
  `threshold_path_dependence`, `locks_into_minority_preference`,
  `below_threshold_still_reversible`, and `constant_returns_same` are concrete
  finite worked examples.
* **No benefit claim:** these theorems characterize one formal reading of SY7;
  they make no empirical claim that applying SY7 improves decisions.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.Base120.Semantics.SY7

abbrev Arrivals := List Bool

/-- Adoption rule with lead threshold `k`: under `increasing = true` and `k ≥ 1`,
    an adopter follows A if `b + k ≤ a`, follows B if `a + k ≤ b`, and otherwise
    follows its own preference `prefA`. With `increasing = false` (constant
    returns) or `k = 0`, it always follows `prefA`. -/
def choose (increasing : Bool) (k nA nB : Nat) (prefA : Bool) : Bool :=
  if increasing && decide (0 < k) then
    if nB + k ≤ nA then true
    else if nA + k ≤ nB then false
    else prefA
  else prefA

def step (increasing : Bool) (k : Nat) (s : Nat × Nat) (p : Bool) : Nat × Nat :=
  if choose increasing k s.1 s.2 p then (s.1 + 1, s.2) else (s.1, s.2 + 1)

def run (increasing : Bool) (k : Nat) (ps : Arrivals) (s : Nat × Nat) : Nat × Nat :=
  ps.foldl (step increasing k) s

/-- Count how many arrivals prefer A (`true`) vs B (`false`). -/
def prefCount : Arrivals → Nat × Nat
  | [] => (0, 0)
  | true :: ps => ((prefCount ps).1 + 1, (prefCount ps).2)
  | false :: ps => ((prefCount ps).1, (prefCount ps).2 + 1)

theorem step_false_true (k a b : Nat) : step false k (a, b) true = (a + 1, b) := by
  simp [step, choose]

theorem step_false_false (k a b : Nat) : step false k (a, b) false = (a, b + 1) := by
  simp [step, choose]

/-- Constant returns: final adoption counts equal initial counts plus
    `prefCount`, independent of arrival order and threshold `k`. -/
theorem constant_returns_counts (k : Nat) (ps : Arrivals) (a b : Nat) :
    run false k ps (a, b) = (a + (prefCount ps).1, b + (prefCount ps).2) := by
  induction ps generalizing a b with
  | nil => simp [run, prefCount]
  | cons p ps ih =>
    cases p with
    | true =>
      have hih := ih (a + 1) b
      unfold run at hih ⊢
      rw [List.foldl_cons, step_false_true, hih]
      simp only [prefCount]
      congr 1 <;> omega
    | false =>
      have hih := ih a (b + 1)
      unfold run at hih ⊢
      rw [List.foldl_cons, step_false_false, hih]
      simp only [prefCount]
      congr 1 <;> omega

theorem prefCount_perm {ps qs : Arrivals} (h : ps.Perm qs) :
    prefCount ps = prefCount qs := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [prefCount, ih]
  | swap x y l => cases x <;> cases y <;> simp [prefCount]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- General contrast & needed-hypothesis witness (pitfall 1): under constant
    returns (`increasing = false`), permutations from the same starting counts
    produce the same final counts. Intermediate counts can differ. -/
theorem constant_returns_order_independent (k : Nat) {ps qs : Arrivals}
    (h : ps.Perm qs) (a b : Nat) :
    run false k ps (a, b) = run false k qs (a, b) := by
  rw [constant_returns_counts, constant_returns_counts, prefCount_perm h]

/-- Success theorem (general, step 3): under increasing returns with positive
    threshold `k ≥ 1`, once A leads B by at least `k` (`b + k ≤ a`), every
    subsequent adopter chooses A regardless of its own preference. -/
theorem lock_in_threshold (k : Nat) (hk : 0 < k) (ps : Arrivals) (a b : Nat)
    (h : b + k ≤ a) :
    run true k ps (a, b) = (a + ps.length, b) := by
  induction ps generalizing a b with
  | nil => simp [run]
  | cons p ps ih =>
    have hs : step true k (a, b) p = (a + 1, b) := by
      simp [step, choose, hk, h]
    have hih := ih (a + 1) b (by omega)
    unfold run at hih ⊢
    rw [List.foldl_cons, hs, hih]
    simp only [List.length_cons]
    congr 1 <;> omega

/-- Needed-hypothesis witness (Point 5): dropping `0 < k` (`k = 0`) disables
    threshold lock-in even though `0 + 0 ≤ 0` holds at `(0, 0)`. -/
theorem zero_threshold_no_lock_in :
    0 + 0 ≤ 0 ∧ run true 0 [false] (0, 0) = (0, 1) ∧
      run true 0 [false] (0, 0) ≠ (0 + 1, 0) := by
  decide

/-- Needed-hypothesis witness (Point 5, from a locked state): starting from
    `(2, 0)` where `0 + 2 ≤ 2` holds, increasing returns locks the next
    B-preferring adopter into A (`(3, 0)`), whereas dropping `increasing = true`
    lets it choose B (`(2, 1)`). -/
theorem constant_returns_escapes_locked_state :
    0 + 2 ≤ 2 ∧ run true 2 [false] (2, 0) = (3, 0) ∧
      run false 2 [false] (2, 0) = (2, 1) := by
  decide

/-- General needed-hypothesis witness (Point 5): strictly below threshold `k`
    (`a < b + k` and `b < a + k`), the next adopter follows its own preference
    rather than locking in. -/
theorem no_lock_in_below_threshold (k a b : Nat) (p : Bool)
    (hA : a < b + k) (hB : b < a + k) :
    choose true k a b p = p := by
  unfold choose
  have hnotA : ¬ (b + k ≤ a) := Nat.not_le_of_gt hA
  have hnotB : ¬ (a + k ≤ b) := Nat.not_le_of_gt hB
  cases hpos : decide (0 < k) <;> simp [hnotA, hnotB]

/-- Concrete worked example (`k = 2`): a single-adopter lead `(1, 0)` is below
    threshold 2 and reverses to `(1, 2)` when two B-preferring adopters arrive. -/
theorem below_threshold_still_reversible :
    run true 2 [false, false] (1, 0) = (1, 2) := by
  decide

/-- Five adopters: two prefer A (`true`), three prefer B (`false`). -/
def orderA : Arrivals := [true, true, false, false, false]
def orderB : Arrivals := [false, false, true, true, false]

/-- Concrete worked example (step 2, `k = 2`): reordering the same five
    adopters flips total lock-in from `(5, 0)` to `(0, 5)`. -/
theorem threshold_path_dependence :
    orderA.Perm orderB ∧
      run true 2 orderA (0, 0) = (5, 0) ∧
      run true 2 orderB (0, 0) = (0, 5) := by
  refine ⟨?_, by decide, by decide⟩
  -- Prove permutation directly via sorted-count / explicit swaps
  have h1 : [true, true, false, false, false].Perm [true, false, true, false, false] :=
    .cons true (.swap false true [false, false])
  have h2 : [true, false, true, false, false].Perm [false, true, true, false, false] :=
    .swap false true [true, false, false]
  have h3 : [false, true, true, false, false].Perm [false, true, false, true, false] :=
    .cons false (.cons true (.swap false true [false]))
  have h4 : [false, true, false, true, false].Perm [false, false, true, true, false] :=
    .cons false (.swap false true [true, false])
  exact h1.trans (h2.trans (h3.trans h4))

/-- Concrete worked example (`k = 2`): under constant returns both orders give
    the exact preference split `(2, 3)`. -/
theorem constant_returns_same :
    run false 2 orderA (0, 0) = (2, 3) ∧ run false 2 orderB (0, 0) = (2, 3) := by
  decide

/-- At threshold 2, the first two arrivals in `orderA` prefer A.
    Their lead causes the three B-preferring arrivals to choose A as well. -/
theorem locks_into_minority_preference :
    (prefCount orderA).1 < (prefCount orderA).2 ∧
      run true 2 orderA (0, 0) = (5, 0) := by
  decide

end HummblFormalization.Base120.Semantics.SY7
