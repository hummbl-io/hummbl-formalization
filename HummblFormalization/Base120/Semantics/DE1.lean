import Init
import HummblFormalization.RecursionExhibit

/-!
# Base120 DE1 Semantics — Root Cause Analysis (5 Whys)

Deepened formal semantics for Base120 **DE1 (Root Cause Analysis / 5 Whys)**
following `docs/protocols/BASE120_DEEPENING_PROTOCOL.md` (sitting beside the
untouched breadth-wave stub `HummblFormalization/Base120_DE1.lean`, linked via
`parent_ids: ["base120-de1-defined"]`). Closes the general-order-dependence gap
recorded in `docs/research/2026-12-23-base120-model-semantics-prior-art.md`
Section 4.

## Binding (Point 1)

* **Public definition** (Base120 registry v1.0.0, <https://hummbl-base120.pages.dev/>,
  checked 2026-12-23): *"Iteratively ask why problems occur until fundamental
  cause emerges."*
* **Source hashes** (`hummbl-io/base120` commit `98a8c99`):
  - `Base120_Canonical_Model_Registry.yaml` — git blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
  - `base120/operators/de/de1.py` — git blob `e5d24c3ab5aee466a71ad8a44cc47bba40617698`
* **Operator reading:** asks "why?" repeatedly up to a budget (step 4: at most
  five whys or a root), verifies that removing the root prevents the problem
  (step 6: but-for check), and warns against assuming a single cause
  (pitfall 3). Step 5's level-change stopping test is not modelled.

## Main results (Points 2–5)

* **Carrier:** events `Nat`, direct-cause map `CauseMap := Nat → List Nat`,
  one-step `why`, `iter`, `IsRoot`, and acyclicity ranking `Ranked`.
* **Success theorems (general):**
  - `why_reaches_root`: in any `Ranked` cause graph, `n ≥ rank e` whys reach a
    root.
  - `why_reaches_root_via_measure`: proved via `RecursionExhibit.measure_converges`
    (with `iter_eq_exhibit_iter` proving the local `iter` equals
    `RecursionExhibit.iter`).
* **Needed-hypothesis witnesses:**
  - `k_whys_not_enough` (general) & `five_whys_stop_early` (concrete cap-5
    instance): dropping `rank e ≤ n` leaves chains of depth `k + 1` short of
    a root after `k` whys.
  - `loop_never_reaches_root` (concrete two-node feedback loop): dropping
    `Ranked` yields a chain that never reaches a root for any `k`.
* **Limits & pitfalls:**
  - `root_depends_on_question_order_general` (general theorem, closing Section 4's
    gap): for **any** cause map where `e`'s first-listed cause `c₁` and
    last-listed cause `c₂` iterate to distinct roots `r₁ ≠ r₂`, following the
    first vs last listed cause finds distinct roots.
  - `overdetermination_defeats_verification` (concrete two-cause worked example,
    Halpern 2016): under disjunctive overdetermination (`a || b`), removing
    either cause alone fails the step-6 but-for check, while removing both
    prevents the problem.

## What this is NOT (Points 6 & 8)

* Step 5's level-change stopping criterion is not modelled.
* `five_whys_stop_early`, `overdetermination_defeats_verification`, and
  `loop_never_reaches_root` are concrete worked examples; `k_whys_not_enough`
  and `root_depends_on_question_order_general` are general theorems.
* Does not model probabilistic causation, causal DAG interventions beyond the
  two-variable boolean witness, or human facilitation quality.
* **No benefit claim:** these theorems characterize one formal reading of DE1;
  they make no empirical claim that applying 5 Whys improves incident outcomes.
* Init-only (+ `RecursionExhibit`, no Mathlib). No `sorry`, `axiom`, `partial`,
  `unsafe`, or `native_decide`.
-/

namespace HummblFormalization.Base120.Semantics.DE1

open HummblFormalization.RecursionExhibit (StrictlyDecreasingOnNonFixed measure_converges)

abbrev CauseMap := Nat → List Nat

def IsRoot (causes : CauseMap) (e : Nat) : Prop := causes e = []

instance (causes : CauseMap) (e : Nat) : Decidable (IsRoot causes e) :=
  inferInstanceAs (Decidable (causes e = []))

/-- One "why?": move to the first listed direct cause; a root stays put. -/
def why (causes : CauseMap) (e : Nat) : Nat :=
  match causes e with
  | [] => e
  | c :: _ => c

/-- Alternative question order: move to the last listed direct cause. -/
def whyLast (causes : CauseMap) (e : Nat) : Nat :=
  match (causes e).reverse with
  | [] => e
  | c :: _ => c

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_fixed {f : Nat → Nat} {x : Nat} (hx : f x = x) (n : Nat) :
    iter f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, hx, ih]

theorem exhibit_iter_shift (f : Nat → Nat) (n x : Nat) :
    HummblFormalization.RecursionExhibit.iter f n (f x) =
      f (HummblFormalization.RecursionExhibit.iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show f (HummblFormalization.RecursionExhibit.iter f n (f x)) =
      f (f (HummblFormalization.RecursionExhibit.iter f n x))
    rw [ih x]

/-- Local `iter` agrees identically with `RecursionExhibit.iter`. -/
theorem iter_eq_exhibit_iter (f : Nat → Nat) (n x : Nat) :
    iter f n x = HummblFormalization.RecursionExhibit.iter f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show iter f n (f x) = f (HummblFormalization.RecursionExhibit.iter f n x)
    rw [ih (f x), exhibit_iter_shift f n x]

/-- Acyclic cause graph: every direct cause has strictly smaller rank. -/
def Ranked (causes : CauseMap) (rank : Nat → Nat) : Prop :=
  ∀ e c, c ∈ causes e → rank c < rank e

/-- Success theorem (general): under `Ranked`, `n ≥ rank e` whys reach a root. -/
theorem why_reaches_root (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank) :
    ∀ n e, rank e ≤ n → IsRoot causes (iter (why causes) n e) := by
  intro n
  induction n with
  | zero =>
    intro e hr
    have hroot : causes e = [] := by
      cases hc : causes e with
      | nil => rfl
      | cons c cs =>
        have := h e c (by simp [hc])
        omega
    simpa [IsRoot, iter] using hroot
  | succ n ih =>
    intro e hr
    show IsRoot causes (iter (why causes) n (why causes e))
    cases hc : causes e with
    | nil =>
      have hw : why causes e = e := by simp [why, hc]
      rw [hw, iter_fixed hw n]
      exact hc
    | cons c cs =>
      have hw : why causes e = c := by simp [why, hc]
      have hlt := h e c (by simp [hc])
      rw [hw]
      exact ih c (by omega)

theorem why_decreasing (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank) :
    StrictlyDecreasingOnNonFixed (why causes) rank := by
  intro e hmove
  cases hc : causes e with
  | nil =>
    have : why causes e = e := by simp [why, hc]
    exact absurd this hmove
  | cons c cs =>
    have hw : why causes e = c := by simp [why, hc]
    rw [hw]
    exact h e c (by simp [hc])

theorem root_of_fixed (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank)
    (e : Nat) (hfix : why causes e = e) : IsRoot causes e := by
  cases hc : causes e with
  | nil => exact hc
  | cons c cs =>
    have hw : why causes e = c := by simp [why, hc]
    have hlt := h e c (by simp [hc])
    rw [hw] at hfix
    rw [hfix] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

/-- Success theorem via `RecursionExhibit.measure_converges`: some `k ≤ rank e`
    whys reach a root. -/
theorem why_reaches_root_via_measure (causes : CauseMap) (rank : Nat → Nat)
    (h : Ranked causes rank) (e : Nat) :
    ∃ k, k ≤ rank e ∧
      IsRoot causes (HummblFormalization.RecursionExhibit.iter (why causes) k e) := by
  obtain ⟨k, hk, hfix⟩ := measure_converges (why causes) rank (why_decreasing causes rank h) e
  exact ⟨k, hk, root_of_fixed causes rank h _ hfix⟩

/-- Linear chain: each positive event is caused by its predecessor; `0` is the root. -/
def chain : CauseMap := fun n => if n = 0 then [] else [n - 1]

theorem chain_iter (k : Nat) : iter (why chain) k (k + 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show iter (why chain) k (why chain (k + 2)) = 1
    have : why chain (k + 2) = k + 1 := by simp [why, chain]
    rw [this, ih]

/-- General limit & needed-hypothesis witness (step 4 budget cap): for any
    fixed budget `k`, event `k + 1` is still not at a root after `k` whys. -/
theorem k_whys_not_enough (k : Nat) : ¬ IsRoot chain (iter (why chain) k (k + 1)) := by
  rw [chain_iter]; decide

/-- Concrete cap-5 instance of `k_whys_not_enough`. -/
theorem five_whys_stop_early : ¬ IsRoot chain (iter (why chain) 5 6) := k_whys_not_enough 5

/-- General limit (pitfall 3, closing Section 4's gap): for ANY cause map and
    event `e` whose first-listed cause `c₁` and last-listed cause `c₂` reach
    distinct roots `r₁ ≠ r₂` in `n` steps under `why` / `whyLast`, the root
    found from `e` in `n + 1` steps depends on question order. -/
theorem root_depends_on_question_order_general (causes : CauseMap) (e c₁ c₂ r₁ r₂ n : Nat)
    (hfirst : why causes e = c₁) (hlast : whyLast causes e = c₂)
    (hr₁ : iter (why causes) n c₁ = r₁) (hr₂ : iter (whyLast causes) n c₂ = r₂)
    (hroot₁ : IsRoot causes r₁) (hroot₂ : IsRoot causes r₂) (hne : r₁ ≠ r₂) :
    IsRoot causes (iter (why causes) (n + 1) e) ∧
    IsRoot causes (iter (whyLast causes) (n + 1) e) ∧
    iter (why causes) (n + 1) e ≠ iter (whyLast causes) (n + 1) e := by
  show IsRoot causes (iter (why causes) n (why causes e)) ∧
    IsRoot causes (iter (whyLast causes) n (whyLast causes e)) ∧
    iter (why causes) n (why causes e) ≠ iter (whyLast causes) n (whyLast causes e)
  rw [hfirst, hlast, hr₁, hr₂]
  exact ⟨hroot₁, hroot₂, hne⟩

/-- Structural equation for concrete disjunctive overdetermination example. -/
def problem (a b : Bool) : Bool := a || b
def preventsA (a b : Bool) : Bool := problem a b && !problem false b
def preventsB (a b : Bool) : Bool := problem a b && !problem a false

/-- Concrete two-cause worked example (step 6 under overdetermination): each
    cause alone suffices, so removing either alone fails the but-for check,
    whereas removing both prevents the problem. -/
theorem overdetermination_defeats_verification :
    problem true false = true ∧ problem false true = true ∧
      preventsA true true = false ∧ preventsB true true = false ∧
      problem false false = false := by
  decide

/-- Concrete two-node feedback loop (`0 ↔ 1`), violating `Ranked`. -/
def loop : CauseMap := fun n => if n = 0 then [1] else if n = 1 then [0] else []

/-- Needed-hypothesis witness (Point 5): dropping `Ranked` admits a feedback
    loop that never reaches a root after any number `k` of whys. -/
theorem loop_never_reaches_root : ∀ k, ¬ IsRoot loop (iter (why loop) k 0) := by
  have hinv : ∀ k x, (x = 0 ∨ x = 1) →
      (iter (why loop) k x = 0 ∨ iter (why loop) k x = 1) := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      show iter (why loop) k (why loop x) = 0 ∨ iter (why loop) k (why loop x) = 1
      apply ih
      rcases hx with rfl | rfl <;> decide
  intro k hroot
  rcases hinv k 0 (Or.inl rfl) with h | h <;> rw [h] at hroot <;>
    exact absurd hroot (by decide)

end HummblFormalization.Base120.Semantics.DE1
