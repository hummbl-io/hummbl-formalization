import Init

/-!
# Rate limiter exhibit — token-bucket capacity invariants, burst bounds, and throughput ceilings

Formalization exhibit for HUMMBL API/agent rate-limiting and traffic-shaping
control (`MISSION.md`: "governance *when stated as theorems*"). Models a total
deterministic discrete token bucket (`capacity`, `refillRate`, `tokens`) driven
by discrete `BucketEvent`s (`consume cost`, `refill`).

## Main results

1. **Hard capacity invariant**: `withinCapacity` (`tokens ≤ capacity`) holds at
   initialization (`fullBucket_withinCapacity`, `emptyBucket_withinCapacity`),
   is preserved by every single `consume` and `refill` event
   (`withinCapacity_preserved`), and holds across every finite event trace
   (`withinCapacity_trace_preserved`). Configuration (`capacity`, `refillRate`)
   is immutable (`config_preserved`, `config_trace_preserved`).
2. **Exact admission & non-draining rejection**: `consume cost` succeeds iff
   `cost ≤ st.tokens` (`affordable_consume_accepted`,
   `exceeding_consume_rejected`); a rejected request leaves the token balance
   strictly unchanged (`rejected_preserves_tokens`); an empty bucket rejects
   every strictly positive-cost request (`empty_denies_positive`) while zero-cost
   requests always succeed without altering tokens (`zero_cost_always_accepted`,
   `zero_cost_preserves_tokens`).
3. **Refill monotonicity & saturation**: a `refill` step never decreases tokens
   (`refill_monotone`) and never exceeds `st.tokens + st.refillRate`
   (`refill_bounded_by_rate`) or `st.capacity` (`refill_capped_by_capacity`).
4. **Exact token conservation & amortized throughput ceiling**: along any finite
   trace of `consume` and `refill` events, `finalTokens + consumedTokens ≤
   initialTokens + refillCount * refillRate` (`bucket_conservation_upper_bound`),
   yielding the amortized throughput ceiling `consumedTokens ≤ initialTokens +
   refillCount * refillRate` (`consumed_bounded_by_initial_plus_refills`) and
   the strict zero-refill burst bound (`burst_bound_without_refill`).

## What this is NOT

* Not a wall-clock nanosecond timer, distributed Redis token bucket, or
  floating-point leaky-bucket implementation.
* Not a claim that any sibling API gateway compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.RateLimiterExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helpers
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

private theorem nat_sub_add_cancel {a b : Nat} (h : a ≤ b) : (b - a) + a = b := by
  induction a generalizing b with
  | zero => exact Nat.add_zero b
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero a' h)
    | succ b' =>
      rw [Nat.succ_sub_succ b' a']
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

-------------------------------------------------------------------------------
-- 1. Token-bucket model & single-step invariants
-------------------------------------------------------------------------------

/-- Token-bucket state: immutable `capacity` and `refillRate`, mutable `tokens`. -/
structure BucketState where
  capacity : Nat
  refillRate : Nat
  tokens : Nat

/-- Discrete events driving the token bucket. -/
inductive BucketEvent where
  | consume (cost : Nat)
  | refill

/-- Verdict for a single bucket event (`allowed` or `throttled`). -/
inductive RateDecision where
  | allowed
  | throttled

/-- Outcome of evaluating a single event. -/
structure StepResult where
  decision : RateDecision
  nextState : BucketState

/-- Fresh bucket initialized at full capacity. -/
def fullBucket (capacity refillRate : Nat) : BucketState :=
  { capacity := capacity, refillRate := refillRate, tokens := capacity }

/-- Fresh bucket initialized empty (0 tokens). -/
def emptyBucket (capacity refillRate : Nat) : BucketState :=
  { capacity := capacity, refillRate := refillRate, tokens := 0 }

/-- Total deterministic single-step token-bucket transition. -/
def evalEvent (st : BucketState) : BucketEvent → StepResult
  | BucketEvent.consume cost =>
    match natLeBool cost st.tokens with
    | true =>
      { decision := RateDecision.allowed
        nextState := { st with tokens := st.tokens - cost } }
    | false =>
      { decision := RateDecision.throttled
        nextState := st }
  | BucketEvent.refill =>
    { decision := RateDecision.allowed
      nextState := { st with tokens := natMin (st.tokens + st.refillRate) st.capacity } }

/-- Successor state after evaluating one event. -/
def stepBucket (st : BucketState) (ev : BucketEvent) : BucketState :=
  (evalEvent st ev).nextState

/-- Evaluate a finite list of bucket events sequentially. -/
def runBucket : List BucketEvent → BucketState → BucketState
  | [], st => st
  | ev :: rest, st => runBucket rest (stepBucket st ev)

/-- Total tokens actually consumed (accepted `consume` events) along a trace. -/
def consumedTokens : List BucketEvent → BucketState → Nat
  | [], _ => 0
  | BucketEvent.consume cost :: rest, st =>
    match natLeBool cost st.tokens with
    | true => cost + consumedTokens rest (stepBucket st (BucketEvent.consume cost))
    | false => consumedTokens rest (stepBucket st (BucketEvent.consume cost))
  | BucketEvent.refill :: rest, st =>
    consumedTokens rest (stepBucket st BucketEvent.refill)

/-- Number of `refill` events occurring in an event trace. -/
def refillCount : List BucketEvent → Nat
  | [] => 0
  | BucketEvent.refill :: rest => refillCount rest + 1
  | BucketEvent.consume _ :: rest => refillCount rest

/-- Hard capacity invariant: available tokens never exceed `capacity`. -/
def withinCapacity (st : BucketState) : Prop :=
  st.tokens ≤ st.capacity

theorem fullBucket_withinCapacity (capacity refillRate : Nat) :
    withinCapacity (fullBucket capacity refillRate) :=
  Nat.le_refl capacity

theorem emptyBucket_withinCapacity (capacity refillRate : Nat) :
    withinCapacity (emptyBucket capacity refillRate) :=
  Nat.zero_le capacity

theorem config_preserved (st : BucketState) (ev : BucketEvent) :
    (stepBucket st ev).capacity = st.capacity ∧
      (stepBucket st ev).refillRate = st.refillRate := by
  cases ev with
  | consume cost =>
    dsimp only [stepBucket, evalEvent]
    cases natLeBool cost st.tokens with
    | true => exact ⟨rfl, rfl⟩
    | false => exact ⟨rfl, rfl⟩
  | refill => exact ⟨rfl, rfl⟩

theorem config_trace_preserved (evs : List BucketEvent) (st : BucketState) :
    (runBucket evs st).capacity = st.capacity ∧
      (runBucket evs st).refillRate = st.refillRate := by
  induction evs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons ev rest ih =>
    have h1 := config_preserved st ev
    have h2 := ih (stepBucket st ev)
    exact ⟨Eq.trans h2.1 h1.1, Eq.trans h2.2 h1.2⟩

theorem withinCapacity_preserved (st : BucketState) (ev : BucketEvent)
    (hw : withinCapacity st) :
    withinCapacity (stepBucket st ev) := by
  cases ev with
  | consume cost =>
    dsimp only [withinCapacity, stepBucket, evalEvent]
    cases natLeBool cost st.tokens with
    | true => exact Nat.le_trans (Nat.sub_le st.tokens cost) hw
    | false => exact hw
  | refill => exact natMin_le_right (st.tokens + st.refillRate) st.capacity

theorem withinCapacity_trace_preserved (evs : List BucketEvent) (st : BucketState)
    (hw : withinCapacity st) :
    withinCapacity (runBucket evs st) := by
  induction evs generalizing st with
  | nil => exact hw
  | cons ev rest ih =>
    exact ih (stepBucket st ev) (withinCapacity_preserved st ev hw)

-------------------------------------------------------------------------------
-- 2. Admission laws, non-draining rejection, and refill bounds
-------------------------------------------------------------------------------

theorem affordable_consume_accepted (st : BucketState) (cost : Nat) (h : cost ≤ st.tokens) :
    (evalEvent st (BucketEvent.consume cost)).decision = RateDecision.allowed := by
  dsimp only [evalEvent]
  have ht : natLeBool cost st.tokens = true := (natLeBool_true_iff cost st.tokens).mpr h
  rw [ht]

theorem exceeding_consume_rejected (st : BucketState) (cost : Nat) (h : st.tokens < cost) :
    (evalEvent st (BucketEvent.consume cost)).decision = RateDecision.throttled := by
  dsimp only [evalEvent]
  have hf : natLeBool cost st.tokens = false := (natLeBool_false_iff cost st.tokens).mpr h
  rw [hf]

theorem rejected_preserves_tokens (st : BucketState) (cost : Nat)
    (hrej : (evalEvent st (BucketEvent.consume cost)).decision = RateDecision.throttled) :
    (stepBucket st (BucketEvent.consume cost)).tokens = st.tokens := by
  dsimp only [stepBucket, evalEvent]
  dsimp only [evalEvent] at hrej
  cases hc : natLeBool cost st.tokens with
  | true =>
    rw [hc] at hrej
    exact RateDecision.noConfusion hrej
  | false => rfl

theorem empty_denies_positive (st : BucketState) (cost : Nat)
    (hempty : st.tokens = 0) (hpos : 0 < cost) :
    (evalEvent st (BucketEvent.consume cost)).decision = RateDecision.throttled := by
  apply exceeding_consume_rejected
  rw [hempty]
  exact hpos

theorem zero_cost_always_accepted (st : BucketState) :
    (evalEvent st (BucketEvent.consume 0)).decision = RateDecision.allowed :=
  rfl

theorem zero_cost_preserves_tokens (st : BucketState) :
    (stepBucket st (BucketEvent.consume 0)).tokens = st.tokens :=
  Nat.sub_zero st.tokens

theorem refill_monotone (st : BucketState) (hw : withinCapacity st) :
    st.tokens ≤ (stepBucket st BucketEvent.refill).tokens :=
  le_natMin (Nat.le_add_right st.tokens st.refillRate) hw

theorem refill_bounded_by_rate (st : BucketState) :
    (stepBucket st BucketEvent.refill).tokens ≤ st.tokens + st.refillRate :=
  natMin_le_left (st.tokens + st.refillRate) st.capacity

theorem refill_capped_by_capacity (st : BucketState) :
    (stepBucket st BucketEvent.refill).tokens ≤ st.capacity :=
  natMin_le_right (st.tokens + st.refillRate) st.capacity

theorem runBucket_append (evs₁ evs₂ : List BucketEvent) (st : BucketState) :
    runBucket (evs₁ ++ evs₂) st = runBucket evs₂ (runBucket evs₁ st) := by
  induction evs₁ generalizing st with
  | nil => rfl
  | cons ev rest ih => exact ih (stepBucket st ev)

-------------------------------------------------------------------------------
-- 3. Token conservation & amortized throughput ceiling
-------------------------------------------------------------------------------

/-- Exact conservation upper bound across any finite sequence of consumes and refills:
    remaining tokens plus total consumed tokens never exceed initial tokens plus
    total possible refill inflow (`refillCount evs * st.refillRate`). -/
theorem bucket_conservation_upper_bound (evs : List BucketEvent) (st : BucketState) :
    (runBucket evs st).tokens + consumedTokens evs st ≤
    st.tokens + refillCount evs * st.refillRate := by
  induction evs generalizing st with
  | nil =>
    unfold runBucket consumedTokens refillCount
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl st.tokens
  | cons ev rest ih =>
    cases ev with
    | consume cost =>
      dsimp only [runBucket, consumedTokens, refillCount]
      cases hc : natLeBool cost st.tokens with
      | true =>
        have hle : cost ≤ st.tokens := (natLeBool_true_iff cost st.tokens).mp hc
        have hstep : (stepBucket st (BucketEvent.consume cost)).tokens = st.tokens - cost := by
          dsimp only [stepBucket, evalEvent]
          rw [hc]
        have hrate : (stepBucket st (BucketEvent.consume cost)).refillRate = st.refillRate :=
          (config_preserved st (BucketEvent.consume cost)).2
        have hrec := ih (stepBucket st (BucketEvent.consume cost))
        rw [hstep, hrate] at hrec
        have hadd : (runBucket rest (stepBucket st (BucketEvent.consume cost))).tokens +
            (cost + consumedTokens rest (stepBucket st (BucketEvent.consume cost))) ≤
            (st.tokens - cost + refillCount rest * st.refillRate) + cost := by
          have h1 := Nat.add_le_add_right hrec cost
          have hlhs : (runBucket rest (stepBucket st (BucketEvent.consume cost))).tokens +
              (cost + consumedTokens rest (stepBucket st (BucketEvent.consume cost))) =
              ((runBucket rest (stepBucket st (BucketEvent.consume cost))).tokens +
                consumedTokens rest (stepBucket st (BucketEvent.consume cost))) + cost := by
            rw [Nat.add_comm cost (consumedTokens rest _), ← Nat.add_assoc]
          rw [hlhs]
          exact h1
        have hrhs : (st.tokens - cost + refillCount rest * st.refillRate) + cost =
            st.tokens + refillCount rest * st.refillRate := by
          rw [Nat.add_assoc, Nat.add_comm (refillCount rest * st.refillRate) cost,
              ← Nat.add_assoc, nat_sub_add_cancel hle]
        rw [hrhs] at hadd
        exact hadd
      | false =>
        have hstep : stepBucket st (BucketEvent.consume cost) = st := by
          dsimp only [stepBucket, evalEvent]
          rw [hc]
        rw [hstep]
        exact ih st
    | refill =>
      dsimp only [runBucket, consumedTokens, refillCount]
      have hrate : (stepBucket st BucketEvent.refill).refillRate = st.refillRate :=
        (config_preserved st BucketEvent.refill).2
      have hrec := ih (stepBucket st BucketEvent.refill)
      rw [hrate] at hrec
      have href : (stepBucket st BucketEvent.refill).tokens ≤ st.tokens + st.refillRate :=
        refill_bounded_by_rate st
      have hbound : (stepBucket st BucketEvent.refill).tokens + refillCount rest * st.refillRate ≤
          st.tokens + (refillCount rest + 1) * st.refillRate := by
        have h1 : (stepBucket st BucketEvent.refill).tokens + refillCount rest * st.refillRate ≤
            (st.tokens + st.refillRate) + refillCount rest * st.refillRate :=
          Nat.add_le_add_right href (refillCount rest * st.refillRate)
        have hmul : (refillCount rest + 1) * st.refillRate =
            refillCount rest * st.refillRate + st.refillRate :=
          Nat.succ_mul (refillCount rest) st.refillRate
        rw [hmul, Nat.add_comm (refillCount rest * st.refillRate) st.refillRate, ← Nat.add_assoc]
        exact h1
      exact Nat.le_trans hrec hbound

/-- Amortized throughput ceiling: total tokens consumed across any finite trace
    never exceed initial tokens plus `refillCount * refillRate`. -/
theorem consumed_bounded_by_initial_plus_refills (evs : List BucketEvent) (st : BucketState) :
    consumedTokens evs st ≤ st.tokens + refillCount evs * st.refillRate :=
  Nat.le_trans
    (Nat.le_add_left (consumedTokens evs st) (runBucket evs st).tokens)
    (bucket_conservation_upper_bound evs st)

/-- Strict zero-refill burst bound: with no refill events, total consumed tokens
    cannot exceed the initial token balance. -/
theorem burst_bound_without_refill (evs : List BucketEvent) (st : BucketState)
    (hnoref : refillCount evs = 0) :
    consumedTokens evs st ≤ st.tokens := by
  have h := consumed_bounded_by_initial_plus_refills evs st
  rw [hnoref, Nat.zero_mul, Nat.add_zero] at h
  exact h

end HummblFormalization.RateLimiterExhibit
