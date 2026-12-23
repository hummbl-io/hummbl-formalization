import Init

/-!
# Cost governor exhibit — hard budget ceilings, monotone spend, and ledger reconciliation

Formalization exhibit for HUMMBL budget-governance and cost-cap enforcement
(`MISSION.md`: "governance *when stated as theorems*"). Models a total
deterministic discrete cost governor operating over integer cost units
(`Nat`), maintaining an immutable `budget`, a monotonically increasing `spent`
accumulator, and exact `acceptedCount` / `rejectedCount` decision tallies.

## Main results

1. **Hard budget ceiling**: `withinBudget` (`spent ≤ budget`) holds at
   initialization (`initState_withinBudget`), is preserved by every admission
   step (`withinBudget_preserved`), and holds across every finite request trace
   (`withinBudget_trace_preserved`). The `budget` cap itself is immutable
   (`budget_preserved`, `budget_trace_preserved`).
2. **Monotone spend & conservation**: `spent` never decreases
   (`spent_monotone`, `spent_trace_monotone`), `remaining` never increases
   (`remaining_antitone`, `remaining_trace_antitone`), and whenever
   `withinBudget st` holds, `remaining st + st.spent = st.budget`
   (`remaining_add_spent`).
3. **Exact admission & fail-closed exhaustion**: a request is accepted iff
   `st.spent + req.cost ≤ st.budget` (`affordable_request_accepted`,
   `exceeding_request_rejected`), rejected requests never alter `spent`
   (`rejected_preserves_spent`), and an exhausted budget (`st.spent = st.budget`)
   rejects every strictly positive-cost request (`exhausted_denies_positive`)
   while permitting zero-cost requests without altering `spent`
   (`exhausted_allows_zero_cost`, `zero_cost_preserves_spent`).
4. **Decision & spend reconciliation**: every request increments
   `acceptedCount + rejectedCount` by exactly `1` (`total_decisions_step`,
   `total_decisions_trace`), final `spent` equals initial `spent` plus the sum
   of accepted request costs (`spent_reconciles_acceptedCost`), and total
   accepted cost over any trace is bounded by initial `remaining`
   (`acceptedCost_bounded_by_remaining`).

## What this is NOT

* Not a floating-point USD billing engine, token-pricing oracle, SQLite
  `costs.db` adapter, or concurrent distributed quota service.
* Not a claim that any sibling Python/TypeScript governor compiles from this
  Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CostGovernorExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helper
-------------------------------------------------------------------------------

/-- Structural `a ≤ b` test reducing definitionally with zero axioms. -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natLeBool_true_iff (a b : Nat) : natLeBool a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => exact ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_succ_le_zero a' h)⟩
    | succ b' =>
      exact ⟨fun h => Nat.succ_le_succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.le_of_succ_le_succ h)⟩

private theorem natLeBool_false_iff (a b : Nat) : natLeBool a b = false ↔ b < a := by
  induction a generalizing b with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero b h)⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ a', fun _ => rfl⟩
    | succ b' =>
      exact ⟨fun h => Nat.succ_lt_succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.lt_of_succ_lt_succ h)⟩

private theorem nat_sub_add_cancel {a b : Nat} (h : a ≤ b) : (b - a) + a = b := by
  induction a generalizing b with
  | zero => exact Nat.add_zero b
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a' h)
    | succ b' =>
      have h' : a' ≤ b' := Nat.le_of_succ_le_succ h
      have hsub : (b' + 1) - (a' + 1) = b' - a' := Nat.succ_sub_succ b' a'
      rw [hsub]
      exact congrArg Nat.succ (ih h')

private theorem nat_sub_le_sub_left {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  induction a generalizing b c with
  | zero =>
    rw [Nat.sub_zero]
    exact Nat.sub_le c b
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a' h)
    | succ b' =>
      cases c with
      | zero =>
        rw [Nat.zero_sub, Nat.zero_sub]
        exact Nat.le_refl 0
      | succ c' =>
        rw [Nat.succ_sub_succ c' b', Nat.succ_sub_succ c' a']
        exact ih (Nat.le_of_succ_le_succ h) c'

private theorem nat_le_sub_of_add_le_left {a b c : Nat} (h : c + a ≤ b) : a ≤ b - c := by
  induction c generalizing b with
  | zero =>
    rw [Nat.zero_add] at h
    rw [Nat.sub_zero]
    exact h
  | succ c' ih =>
    cases b with
    | zero =>
      rw [Nat.succ_add] at h
      exact False.elim (Nat.not_succ_le_zero (c' + a) h)
    | succ b' =>
      rw [Nat.succ_add] at h
      rw [Nat.succ_sub_succ b' c']
      exact ih (Nat.le_of_succ_le_succ h)

-------------------------------------------------------------------------------
-- 1. Cost governor model & core invariants
-------------------------------------------------------------------------------

/-- Immutable cap (`budget`), cumulative `spent`, and exact decision counters. -/
structure BudgetState where
  budget : Nat
  spent : Nat
  acceptedCount : Nat
  rejectedCount : Nat

/-- Binary admission verdict returned by the cost governor. -/
inductive Decision where
  | accepted
  | rejected

/-- Discrete spend request denominated in integer cost units. -/
structure SpendRequest where
  cost : Nat

/-- Combined verdict and successor state of a single governor evaluation. -/
structure StepOutcome where
  decision : Decision
  nextState : BudgetState

/-- Fresh budget state with zero spend and zero decisions. -/
def initState (budget : Nat) : BudgetState :=
  { budget := budget, spent := 0, acceptedCount := 0, rejectedCount := 0 }

/-- Remaining headroom under the budget ceiling (saturating at 0). -/
def remaining (st : BudgetState) : Nat :=
  st.budget - st.spent

/-- Structural affordability predicate: `st.spent + cost ≤ st.budget`. -/
def canAfford (st : BudgetState) (cost : Nat) : Bool :=
  natLeBool (st.spent + cost) st.budget

/-- Total deterministic single-request cost-governor evaluation. -/
def evaluate (st : BudgetState) (req : SpendRequest) : StepOutcome :=
  match canAfford st req.cost with
  | true =>
    { decision := Decision.accepted
      nextState :=
        { budget := st.budget
          spent := st.spent + req.cost
          acceptedCount := st.acceptedCount + 1
          rejectedCount := st.rejectedCount } }
  | false =>
    { decision := Decision.rejected
      nextState :=
        { budget := st.budget
          spent := st.spent
          acceptedCount := st.acceptedCount
          rejectedCount := st.rejectedCount + 1 } }

/-- Successor state after evaluating one request. -/
def stepCost (st : BudgetState) (req : SpendRequest) : BudgetState :=
  (evaluate st req).nextState

/-- Evaluate a finite list of spend requests sequentially from `st`. -/
def runRequests : List SpendRequest → BudgetState → BudgetState
  | [], st => st
  | req :: rest, st => runRequests rest (stepCost st req)

/-- Sum of costs of all accepted requests along a finite request trace. -/
def acceptedCost : List SpendRequest → BudgetState → Nat
  | [], _ => 0
  | req :: rest, st =>
    match canAfford st req.cost with
    | true => req.cost + acceptedCost rest (stepCost st req)
    | false => acceptedCost rest (stepCost st req)

/-- Hard budget ceiling invariant: cumulative spend never exceeds `budget`. -/
def withinBudget (st : BudgetState) : Prop :=
  st.spent ≤ st.budget

theorem initState_withinBudget (budget : Nat) :
    withinBudget (initState budget) :=
  Nat.zero_le budget

theorem initState_remaining (budget : Nat) :
    remaining (initState budget) = budget :=
  Nat.sub_zero budget

theorem budget_preserved (st : BudgetState) (req : SpendRequest) :
    (stepCost st req).budget = st.budget := by
  unfold stepCost evaluate
  cases canAfford st req.cost with
  | true => rfl
  | false => rfl

theorem budget_trace_preserved (reqs : List SpendRequest) (st : BudgetState) :
    (runRequests reqs st).budget = st.budget := by
  induction reqs generalizing st with
  | nil => rfl
  | cons req rest ih =>
    exact Eq.trans (ih (stepCost st req)) (budget_preserved st req)

theorem spent_monotone (st : BudgetState) (req : SpendRequest) :
    st.spent ≤ (stepCost st req).spent := by
  unfold stepCost evaluate
  cases canAfford st req.cost with
  | true => exact Nat.le_add_right st.spent req.cost
  | false => exact Nat.le_refl st.spent

theorem spent_trace_monotone (reqs : List SpendRequest) (st : BudgetState) :
    st.spent ≤ (runRequests reqs st).spent := by
  induction reqs generalizing st with
  | nil => exact Nat.le_refl st.spent
  | cons req rest ih =>
    exact Nat.le_trans (spent_monotone st req) (ih (stepCost st req))

theorem withinBudget_preserved (st : BudgetState) (req : SpendRequest)
    (hw : withinBudget st) :
    withinBudget (stepCost st req) := by
  unfold withinBudget stepCost evaluate
  cases h : canAfford st req.cost with
  | true => exact (natLeBool_true_iff (st.spent + req.cost) st.budget).mp h
  | false => exact hw

theorem withinBudget_trace_preserved (reqs : List SpendRequest) (st : BudgetState)
    (hw : withinBudget st) :
    withinBudget (runRequests reqs st) := by
  induction reqs generalizing st with
  | nil => exact hw
  | cons req rest ih =>
    exact ih (stepCost st req) (withinBudget_preserved st req hw)

theorem remaining_add_spent (st : BudgetState) (hw : withinBudget st) :
    remaining st + st.spent = st.budget :=
  nat_sub_add_cancel hw

theorem remaining_antitone (st : BudgetState) (req : SpendRequest) :
    remaining (stepCost st req) ≤ remaining st := by
  unfold remaining
  rw [budget_preserved st req]
  exact nat_sub_le_sub_left (spent_monotone st req) st.budget

theorem remaining_trace_antitone (reqs : List SpendRequest) (st : BudgetState) :
    remaining (runRequests reqs st) ≤ remaining st := by
  unfold remaining
  rw [budget_trace_preserved reqs st]
  exact nat_sub_le_sub_left (spent_trace_monotone reqs st) st.budget

-------------------------------------------------------------------------------
-- 2. Exact admission, fail-closed exhaustion, and trace composition
-------------------------------------------------------------------------------

theorem affordable_request_accepted (st : BudgetState) (req : SpendRequest)
    (h : st.spent + req.cost ≤ st.budget) :
    (evaluate st req).decision = Decision.accepted := by
  unfold evaluate
  have ht : canAfford st req.cost = true :=
    (natLeBool_true_iff (st.spent + req.cost) st.budget).mpr h
  rw [ht]

theorem exceeding_request_rejected (st : BudgetState) (req : SpendRequest)
    (h : st.budget < st.spent + req.cost) :
    (evaluate st req).decision = Decision.rejected := by
  unfold evaluate
  have hf : canAfford st req.cost = false :=
    (natLeBool_false_iff (st.spent + req.cost) st.budget).mpr h
  rw [hf]

theorem rejected_preserves_spent (st : BudgetState) (req : SpendRequest)
    (hrej : (evaluate st req).decision = Decision.rejected) :
    (stepCost st req).spent = st.spent := by
  unfold stepCost evaluate
  unfold evaluate at hrej
  cases hc : canAfford st req.cost with
  | true =>
    rw [hc] at hrej
    exact Decision.noConfusion hrej
  | false => rfl

theorem exhausted_denies_positive (st : BudgetState) (req : SpendRequest)
    (hex : st.spent = st.budget) (hpos : 0 < req.cost) :
    (evaluate st req).decision = Decision.rejected := by
  apply exceeding_request_rejected
  rw [hex]
  have hlt : st.budget + 0 < st.budget + req.cost := Nat.add_lt_add_left hpos st.budget
  rw [Nat.add_zero] at hlt
  exact hlt

theorem exhausted_allows_zero_cost (st : BudgetState) (hw : withinBudget st) :
    (evaluate st { cost := 0 }).decision = Decision.accepted := by
  apply affordable_request_accepted
  rw [Nat.add_zero]
  exact hw

theorem zero_cost_preserves_spent (st : BudgetState) :
    (stepCost st { cost := 0 }).spent = st.spent := by
  unfold stepCost evaluate
  cases canAfford st 0 with
  | true => exact Nat.add_zero st.spent
  | false => rfl

theorem runRequests_append (reqs₁ reqs₂ : List SpendRequest) (st : BudgetState) :
    runRequests (reqs₁ ++ reqs₂) st = runRequests reqs₂ (runRequests reqs₁ st) := by
  induction reqs₁ generalizing st with
  | nil => rfl
  | cons req rest ih => exact ih (stepCost st req)

-------------------------------------------------------------------------------
-- 3. Decision-count conservation & spend ledger reconciliation
-------------------------------------------------------------------------------

theorem total_decisions_step (st : BudgetState) (req : SpendRequest) :
    (stepCost st req).acceptedCount + (stepCost st req).rejectedCount =
    st.acceptedCount + st.rejectedCount + 1 := by
  unfold stepCost evaluate
  cases canAfford st req.cost with
  | true =>
    dsimp only
    rw [Nat.add_assoc, Nat.add_comm 1 st.rejectedCount, ← Nat.add_assoc]
  | false =>
    dsimp only
    rw [Nat.add_assoc]

theorem total_decisions_trace (reqs : List SpendRequest) (st : BudgetState) :
    (runRequests reqs st).acceptedCount + (runRequests reqs st).rejectedCount =
    st.acceptedCount + st.rejectedCount + reqs.length := by
  induction reqs generalizing st with
  | nil => exact (Nat.add_zero _).symm
  | cons req rest ih =>
    rw [runRequests, ih (stepCost st req), total_decisions_step st req]
    change st.acceptedCount + st.rejectedCount + 1 + rest.length =
      st.acceptedCount + st.rejectedCount + (rest.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem spent_reconciles_acceptedCost (reqs : List SpendRequest) (st : BudgetState) :
    (runRequests reqs st).spent = st.spent + acceptedCost reqs st := by
  induction reqs generalizing st with
  | nil => exact (Nat.add_zero st.spent).symm
  | cons req rest ih =>
    unfold runRequests acceptedCost
    cases hc : canAfford st req.cost with
    | true =>
      have hstep : (stepCost st req).spent = st.spent + req.cost := by
        unfold stepCost evaluate
        rw [hc]
      rw [ih (stepCost st req), hstep, Nat.add_assoc]
    | false =>
      have hstep : (stepCost st req).spent = st.spent := by
        unfold stepCost evaluate
        rw [hc]
      rw [ih (stepCost st req), hstep]

theorem acceptedCost_bounded_by_remaining (reqs : List SpendRequest) (st : BudgetState)
    (hw : withinBudget st) :
    acceptedCost reqs st ≤ remaining st := by
  have hwb : (runRequests reqs st).spent ≤ (runRequests reqs st).budget :=
    withinBudget_trace_preserved reqs st hw
  rw [spent_reconciles_acceptedCost reqs st, budget_trace_preserved reqs st] at hwb
  exact nat_le_sub_of_add_le_left hwb

end HummblFormalization.CostGovernorExhibit
