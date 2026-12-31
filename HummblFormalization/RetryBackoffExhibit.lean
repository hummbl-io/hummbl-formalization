import Init

/-!
# Retry backoff exhibit — bounded exponential delay, cumulative wait ceilings, and finite termination

Formalization exhibit for HUMMBL retry-policy governance and resilient adapter
control (`MISSION.md`: "governance *when stated as theorems*"). Models a
deterministic capped exponential-backoff retry state machine (`RetryPolicy`:
`baseDelay`, `maxDelay`, `maxRetries`) driven by discrete `AttemptResult`s
(`ok`, `transientErr`, `fatalErr`).

## Main results

1. **Exponential backoff monotonicity & bounds**: `pow2` is strictly positive
   (`pow2_pos`) and monotone (`pow2_monotone`); `backoffDelay pol attempt` is
   always bounded above by `pol.maxDelay` (`backoffDelay_le_cap`), monotonically
   non-decreasing in `attempt` (`backoffDelay_monotone`), bounded above by
   `pol.baseDelay` at attempt `0` (`backoffDelay_zero_le_base`), and bounded
   below by `natMin pol.maxDelay pol.baseDelay` (`backoffDelay_ge_floor`).
2. **Terminal absorption & fail-fast fatal errors**: `succeeded` and
   `exhausted` are strictly absorbing across arbitrary traces
   (`succeeded_absorbing_trace`, `exhausted_absorbing_trace`), and `fatalErr`
   aborts immediately into `exhausted` without adding backoff delay
   (`fatalErr_aborts_immediately`).
3. **Global retry-budget & cumulative wait-time ceiling**: `WellFormed`
   (bounding retry attempts by `pol.maxRetries` and cumulative wait by
   `pol.maxRetries * pol.maxDelay`) holds initially (`wellFormed_init`), is
   preserved by every transition (`wellFormed_preserved`), and holds across
   every finite attempt trace (`wellFormed_trace_preserved`), yielding the
   global wait-time ceiling (`totalWait_bounded_by_budget`).
4. **Guaranteed finite termination**: from `inProgress 0 0`, at most
   `pol.maxRetries + 1` consecutive `transientErr` outcomes deterministically
   terminate in `exhausted` (`transient_burst_terminates`), ruling out
   unbounded retry loops.

## What this is NOT

* Not a randomized full-jitter / decorrelated-jitter PRNG scheduler, async
  timer runtime, or HTTP client middleware.
* Not a claim that any sibling Python/TypeScript retry wrapper compiles from
  this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.RetryBackoffExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helpers
-------------------------------------------------------------------------------

/-- Structural `a ≤ b` test on `Nat`, zero axioms. -/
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

/-- Structural minimum of two natural numbers, zero axioms. -/
def natMin (a b : Nat) : Nat :=
  match natLeBool a b with
  | true => a
  | false => b

private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases h : natLeBool a b with
  | true => exact Nat.le_refl a
  | false => exact Nat.le_of_lt ((natLeBool_false_iff a b).mp h)

private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases h : natLeBool a b with
  | true => exact (natLeBool_true_iff a b).mp h
  | false => exact Nat.le_refl b

private theorem le_natMin {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) : x ≤ natMin a b := by
  unfold natMin
  cases natLeBool a b with
  | true => exact ha
  | false => exact hb

private theorem natMin_mono_right {a b₁ b₂ : Nat} (hb : b₁ ≤ b₂) :
    natMin a b₁ ≤ natMin a b₂ :=
  le_natMin (natMin_le_left a b₁) (Nat.le_trans (natMin_le_right a b₁) hb)

private theorem mul_le_mul_left_struct (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction h with
  | refl => exact Nat.le_refl (c * a)
  | @step m _ ih =>
    exact Nat.le_trans ih (Nat.le_add_right (c * m) c)

private theorem mul_le_mul_right_struct {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction h with
  | refl => exact Nat.le_refl (a * c)
  | @step m _ ih =>
    have hstep : m * c ≤ (m + 1) * c := by
      rw [Nat.succ_mul]
      exact Nat.le_add_right (m * c) c
    exact Nat.le_trans ih hstep

private theorem mul_one_struct (a : Nat) : a * 1 = a :=
  Nat.zero_add a

-------------------------------------------------------------------------------
-- 1. Capped exponential backoff schedule
-------------------------------------------------------------------------------

/-- Configuration for a bounded exponential-backoff retry policy. -/
structure RetryPolicy where
  baseDelay : Nat
  maxDelay : Nat
  maxRetries : Nat

/-- Structural powers of two (`2^n`), zero axioms. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

/-- Capped exponential backoff delay for retry index `attempt`. -/
def backoffDelay (pol : RetryPolicy) (attempt : Nat) : Nat :=
  natMin pol.maxDelay (pol.baseDelay * pow2 attempt)

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n' ih =>
    change 0 < pow2 n' + pow2 n'
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right (pow2 n') (pow2 n'))

theorem pow2_monotone {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction h with
  | refl => exact Nat.le_refl (pow2 a)
  | @step m _ ih =>
    change pow2 a ≤ pow2 m + pow2 m
    exact Nat.le_trans ih (Nat.le_add_right (pow2 m) (pow2 m))

theorem backoffDelay_le_cap (pol : RetryPolicy) (attempt : Nat) :
    backoffDelay pol attempt ≤ pol.maxDelay :=
  natMin_le_left pol.maxDelay (pol.baseDelay * pow2 attempt)

theorem backoffDelay_monotone (pol : RetryPolicy) {a b : Nat} (h : a ≤ b) :
    backoffDelay pol a ≤ backoffDelay pol b :=
  natMin_mono_right (mul_le_mul_left_struct pol.baseDelay (pow2_monotone h))

theorem backoffDelay_zero_le_base (pol : RetryPolicy) :
    backoffDelay pol 0 ≤ pol.baseDelay := by
  unfold backoffDelay pow2
  rw [mul_one_struct]
  exact natMin_le_right pol.maxDelay pol.baseDelay

theorem backoffDelay_ge_floor (pol : RetryPolicy) (attempt : Nat) :
    natMin pol.maxDelay pol.baseDelay ≤ backoffDelay pol attempt := by
  have h0 : natMin pol.maxDelay pol.baseDelay = backoffDelay pol 0 := by
    unfold backoffDelay pow2
    rw [mul_one_struct]
  rw [h0]
  exact backoffDelay_monotone pol (Nat.zero_le attempt)

-------------------------------------------------------------------------------
-- 2. Retry state machine, cumulative wait ceiling, and finite termination
-------------------------------------------------------------------------------

/-- Retry execution state tracking prior failures/attempts and cumulative wait. -/
inductive RetryState where
  | inProgress (retriesUsed : Nat) (totalWait : Nat)
  | succeeded (attempts : Nat) (totalWait : Nat)
  | exhausted (totalWait : Nat)

/-- Outcome of a single attempt. -/
inductive AttemptResult where
  | ok
  | transientErr
  | fatalErr

/-- Total deterministic single-step retry transition. -/
def stepRetry (pol : RetryPolicy) (st : RetryState) (res : AttemptResult) : RetryState :=
  match st with
  | RetryState.inProgress used w =>
    match res with
    | AttemptResult.ok => RetryState.succeeded (used + 1) w
    | AttemptResult.fatalErr => RetryState.exhausted w
    | AttemptResult.transientErr =>
      match natLeBool pol.maxRetries used with
      | true => RetryState.exhausted w
      | false => RetryState.inProgress (used + 1) (w + backoffDelay pol used)
  | RetryState.succeeded a w =>
    match res with
    | AttemptResult.ok => RetryState.succeeded a w
    | AttemptResult.transientErr => RetryState.succeeded a w
    | AttemptResult.fatalErr => RetryState.succeeded a w
  | RetryState.exhausted w =>
    match res with
    | AttemptResult.ok => RetryState.exhausted w
    | AttemptResult.transientErr => RetryState.exhausted w
    | AttemptResult.fatalErr => RetryState.exhausted w

/-- Execute a finite sequence of attempt outcomes sequentially. -/
def runRetries (pol : RetryPolicy) : List AttemptResult → RetryState → RetryState
  | [], st => st
  | res :: rest, st => runRetries pol rest (stepRetry pol st res)

/-- Repeat an attempt outcome `n` times. -/
def replicateRes : Nat → AttemptResult → List AttemptResult
  | 0, _ => []
  | n + 1, res => res :: replicateRes n res

/-- Extract cumulative wait time from any retry state. -/
def stateWait : RetryState → Nat
  | RetryState.inProgress _ w => w
  | RetryState.succeeded _ w => w
  | RetryState.exhausted w => w

/-- Reachability invariant bounding retries used and cumulative backoff wait. -/
def WellFormed (pol : RetryPolicy) : RetryState → Prop
  | RetryState.inProgress used w => used ≤ pol.maxRetries ∧ w ≤ used * pol.maxDelay
  | RetryState.succeeded a w => a ≤ pol.maxRetries + 1 ∧ w ≤ pol.maxRetries * pol.maxDelay
  | RetryState.exhausted w => w ≤ pol.maxRetries * pol.maxDelay

theorem runRetries_append (pol : RetryPolicy) (rs₁ rs₂ : List AttemptResult) (st : RetryState) :
    runRetries pol (rs₁ ++ rs₂) st = runRetries pol rs₂ (runRetries pol rs₁ st) := by
  induction rs₁ generalizing st with
  | nil => rfl
  | cons r rest ih => exact ih (stepRetry pol st r)

theorem succeeded_absorbing_step (pol : RetryPolicy) (a w : Nat) (res : AttemptResult) :
    stepRetry pol (RetryState.succeeded a w) res = RetryState.succeeded a w := by
  cases res <;> rfl

theorem succeeded_absorbing_trace (pol : RetryPolicy) (a w : Nat) (rs : List AttemptResult) :
    runRetries pol rs (RetryState.succeeded a w) = RetryState.succeeded a w := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    change runRetries pol rest (stepRetry pol (RetryState.succeeded a w) r) =
      RetryState.succeeded a w
    rw [succeeded_absorbing_step pol a w r]
    exact ih

theorem exhausted_absorbing_step (pol : RetryPolicy) (w : Nat) (res : AttemptResult) :
    stepRetry pol (RetryState.exhausted w) res = RetryState.exhausted w := by
  cases res <;> rfl

theorem exhausted_absorbing_trace (pol : RetryPolicy) (w : Nat) (rs : List AttemptResult) :
    runRetries pol rs (RetryState.exhausted w) = RetryState.exhausted w := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    change runRetries pol rest (stepRetry pol (RetryState.exhausted w) r) =
      RetryState.exhausted w
    rw [exhausted_absorbing_step pol w r]
    exact ih

theorem fatalErr_aborts_immediately (pol : RetryPolicy) (used w : Nat) :
    stepRetry pol (RetryState.inProgress used w) AttemptResult.fatalErr =
    RetryState.exhausted w :=
  rfl

theorem wellFormed_init (pol : RetryPolicy) :
    WellFormed pol (RetryState.inProgress 0 0) :=
  ⟨Nat.zero_le pol.maxRetries, Nat.zero_le _⟩

theorem wellFormed_preserved (pol : RetryPolicy) (st : RetryState) (res : AttemptResult)
    (hwf : WellFormed pol st) :
    WellFormed pol (stepRetry pol st res) := by
  cases st with
  | inProgress used w =>
    cases res with
    | ok =>
      exact ⟨Nat.succ_le_succ hwf.1,
        Nat.le_trans hwf.2 (mul_le_mul_right_struct hwf.1 pol.maxDelay)⟩
    | fatalErr =>
      exact Nat.le_trans hwf.2 (mul_le_mul_right_struct hwf.1 pol.maxDelay)
    | transientErr =>
      dsimp only [stepRetry]
      cases hle : natLeBool pol.maxRetries used with
      | true =>
        exact Nat.le_trans hwf.2 (mul_le_mul_right_struct hwf.1 pol.maxDelay)
      | false =>
        have hlt : used < pol.maxRetries := (natLeBool_false_iff pol.maxRetries used).mp hle
        constructor
        · exact hlt
        · have hstep : w + backoffDelay pol used ≤ used * pol.maxDelay + pol.maxDelay :=
            Nat.add_le_add hwf.2 (backoffDelay_le_cap pol used)
          rw [← Nat.succ_mul used pol.maxDelay] at hstep
          exact hstep
  | succeeded a w =>
    cases res <;> exact hwf
  | exhausted w =>
    cases res <;> exact hwf

theorem wellFormed_trace_preserved (pol : RetryPolicy) (rs : List AttemptResult)
    (st : RetryState) (hwf : WellFormed pol st) :
    WellFormed pol (runRetries pol rs st) := by
  induction rs generalizing st with
  | nil => exact hwf
  | cons r rest ih => exact ih (stepRetry pol st r) (wellFormed_preserved pol st r hwf)

/-- Global cumulative wait ceiling: from any well-formed state, total backoff
    wait after any finite attempt trace never exceeds `pol.maxRetries * pol.maxDelay`. -/
theorem totalWait_bounded_by_budget (pol : RetryPolicy) (rs : List AttemptResult)
    (st : RetryState) (hwf : WellFormed pol st) :
    stateWait (runRetries pol rs st) ≤ pol.maxRetries * pol.maxDelay := by
  have hw := wellFormed_trace_preserved pol rs st hwf
  cases hst : runRetries pol rs st with
  | inProgress used w =>
    rw [hst] at hw
    exact Nat.le_trans hw.2 (mul_le_mul_right_struct hw.1 pol.maxDelay)
  | succeeded a w =>
    rw [hst] at hw
    exact hw.2
  | exhausted w =>
    rw [hst] at hw
    exact hw

private theorem transient_steps_inProgress (pol : RetryPolicy) (k used w : Nat)
    (hle : used + k ≤ pol.maxRetries) :
    ∃ w', runRetries pol (replicateRes k AttemptResult.transientErr)
        (RetryState.inProgress used w) =
      RetryState.inProgress (used + k) w' := by
  induction k generalizing used w with
  | zero => exact ⟨w, rfl⟩
  | succ k' ih =>
    have hlt : used < pol.maxRetries := by
      have h1 : used + 1 ≤ used + (k' + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k')) used
      exact Nat.le_trans h1 hle
    have hstep : stepRetry pol (RetryState.inProgress used w) AttemptResult.transientErr =
        RetryState.inProgress (used + 1) (w + backoffDelay pol used) := by
      dsimp only [stepRetry]
      have hf : natLeBool pol.maxRetries used = false :=
        (natLeBool_false_iff pol.maxRetries used).mpr hlt
      rw [hf]
    change ∃ w', runRetries pol (replicateRes k' AttemptResult.transientErr)
      (stepRetry pol (RetryState.inProgress used w) AttemptResult.transientErr) =
      RetryState.inProgress (used + (k' + 1)) w'
    rw [hstep]
    have hassoc : (used + 1) + k' = used + (k' + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k', ← Nat.add_assoc]
    have hle' : (used + 1) + k' ≤ pol.maxRetries := by
      rw [hassoc]
      exact hle
    cases ih (used + 1) (w + backoffDelay pol used) hle' with
    | intro w' hw' =>
      rw [hassoc] at hw'
      exact ⟨w', hw'⟩

private theorem replicateRes_succ_right (k : Nat) (res : AttemptResult) :
    replicateRes (k + 1) res = replicateRes k res ++ [res] := by
  induction k with
  | zero => rfl
  | succ k' ih => exact congrArg (List.cons res) ih

/-- Guaranteed finite termination: `pol.maxRetries + 1` consecutive transient
    failures from `inProgress 0 0` deterministically enter `exhausted`. -/
theorem transient_burst_terminates (pol : RetryPolicy) :
    ∃ w, runRetries pol (replicateRes (pol.maxRetries + 1) AttemptResult.transientErr)
        (RetryState.inProgress 0 0) =
      RetryState.exhausted w := by
  rw [replicateRes_succ_right pol.maxRetries AttemptResult.transientErr, runRetries_append]
  have hle : 0 + pol.maxRetries ≤ pol.maxRetries := by
    rw [Nat.zero_add]
    exact Nat.le_refl pol.maxRetries
  cases transient_steps_inProgress pol pol.maxRetries 0 0 hle with
  | intro w hw =>
    rw [hw, Nat.zero_add]
    refine ⟨w, ?_⟩
    change stepRetry pol (RetryState.inProgress pol.maxRetries w) AttemptResult.transientErr =
      RetryState.exhausted w
    dsimp only [stepRetry]
    have ht : natLeBool pol.maxRetries pol.maxRetries = true :=
      (natLeBool_true_iff pol.maxRetries pol.maxRetries).mpr (Nat.le_refl pol.maxRetries)
    rw [ht]

end HummblFormalization.RetryBackoffExhibit
