import Init

/-!
# Circuit breaker exhibit — fault-isolation state machine, safety invariants, and recovery liveness

Formalization exhibit for HUMMBL adapter resilience and fault-isolation control
(`MISSION.md`: "governance *when stated as theorems*"). Models a total
deterministic three-state circuit breaker (`closed failures`, `openState remaining`,
`halfOpen`) driven by discrete `Event`s (`success`, `failure`, `tick`) under an
explicit `Config` (`threshold`, `cooldown`).

## Main results

1. **Fail-closed open-state isolation**: `openState` denies all requests
   (`open_denies_requests`) and ignores failure bursts without leaving the open
   state (`open_stays_open_under_failures`).
2. **State transition guarantees**: a success in `closed` resets consecutive
   failures to `0` (`closed_success_resets_failures`); a failed probe in
   `halfOpen` immediately re-enters `openState cfg.cooldown`
   (`halfOpen_failure_reopens`); a successful probe closes cleanly to
   `closed 0` (`halfOpen_success_closes`).
3. **Global reachability invariant**: whenever `0 < cfg.threshold`, `WellFormed`
   (`failures < cfg.threshold` in `closed`, `remaining ≤ cfg.cooldown` in
   `openState`) is preserved by every single transition (`wellFormed_preserved`)
   and across every finite event trace (`wellFormed_trace_preserved`).
4. **Exact trip threshold**: starting from `closed 0` with `0 < cfg.threshold`,
   exactly `cfg.threshold` consecutive failures deterministically trip the
   breaker into `openState cfg.cooldown` (`threshold_failures_trip_open`),
   while strictly fewer than `cfg.threshold` failures remain `closed`
   (`fewer_failures_stay_closed`).
5. **Exact cooldown safety & recovery liveness**: from `openState r`, any
   `k ≤ r` ticks leave the breaker in `openState (r - k)` (`open_fewer_ticks_stay_open`)
   and therefore continue denying requests (`open_fewer_ticks_deny_requests`);
   exactly `r + 1` ticks advance deterministically to `halfOpen`
   (`open_ticks_to_halfOpen`), so `cfg.cooldown + 1` ticks followed by a
   successful probe recover to `closed 0` (`open_cooldown_recovery_liveness`),
   whereas a failed probe re-trips to `openState cfg.cooldown`
   (`open_cooldown_failed_probe_reopens`).

## What this is NOT

* Not a real-time clock, sliding-window error-rate estimator, or concurrent
  distributed circuit breaker implementation in Python/TypeScript.
* Not a claim that any sibling service adapter compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CircuitBreakerExhibit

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

-------------------------------------------------------------------------------
-- 1. Circuit breaker model & single-step transition laws
-------------------------------------------------------------------------------

/-- Configuration bounding consecutive failures before tripping and cooldown ticks. -/
structure Config where
  threshold : Nat
  cooldown : Nat

/-- Three-mode circuit breaker state machine. -/
inductive BreakerState where
  | closed (failures : Nat)
  | openState (remaining : Nat)
  | halfOpen

/-- Discrete events driving the circuit breaker. -/
inductive Event where
  | success
  | failure
  | tick

/-- Admission gate: requests are allowed in `closed` and `halfOpen`, denied in `openState`. -/
def allowsRequest : BreakerState → Bool
  | BreakerState.closed _ => true
  | BreakerState.openState _ => false
  | BreakerState.halfOpen => true

/-- Total deterministic single-step transition function. -/
def stepBreaker (cfg : Config) (st : BreakerState) (ev : Event) : BreakerState :=
  match st with
  | BreakerState.closed f =>
    match ev with
    | Event.success => BreakerState.closed 0
    | Event.failure =>
      match natLeBool cfg.threshold (f + 1) with
      | true => BreakerState.openState cfg.cooldown
      | false => BreakerState.closed (f + 1)
    | Event.tick => BreakerState.closed f
  | BreakerState.openState r =>
    match ev with
    | Event.success => BreakerState.openState r
    | Event.failure => BreakerState.openState r
    | Event.tick =>
      match r with
      | 0 => BreakerState.halfOpen
      | r' + 1 => BreakerState.openState r'
  | BreakerState.halfOpen =>
    match ev with
    | Event.success => BreakerState.closed 0
    | Event.failure => BreakerState.openState cfg.cooldown
    | Event.tick => BreakerState.halfOpen

/-- Execute a finite list of events sequentially from initial state `st`. -/
def runEvents (cfg : Config) : List Event → BreakerState → BreakerState
  | [], st => st
  | ev :: evs, st => runEvents cfg evs (stepBreaker cfg st ev)

/-- Repeat a single event `n` times. -/
def replicateEv : Nat → Event → List Event
  | 0, _ => []
  | n + 1, ev => ev :: replicateEv n ev

/-- Reachability invariant: closed failure count stays strictly below threshold
    and open remaining cooldown never exceeds `cfg.cooldown`. -/
def WellFormed (cfg : Config) : BreakerState → Prop
  | BreakerState.closed f => f < cfg.threshold
  | BreakerState.openState r => r ≤ cfg.cooldown
  | BreakerState.halfOpen => True

theorem runEvents_append (cfg : Config) (evs₁ evs₂ : List Event) (st : BreakerState) :
    runEvents cfg (evs₁ ++ evs₂) st = runEvents cfg evs₂ (runEvents cfg evs₁ st) := by
  induction evs₁ generalizing st with
  | nil => rfl
  | cons ev rest ih => exact ih (stepBreaker cfg st ev)

theorem open_denies_requests (r : Nat) :
    allowsRequest (BreakerState.openState r) = false :=
  rfl

theorem closed_allows_requests (f : Nat) :
    allowsRequest (BreakerState.closed f) = true :=
  rfl

theorem halfOpen_allows_requests :
    allowsRequest BreakerState.halfOpen = true :=
  rfl

theorem open_stays_open_under_failures (cfg : Config) (r k : Nat) :
    runEvents cfg (replicateEv k Event.failure) (BreakerState.openState r) =
    BreakerState.openState r := by
  induction k with
  | zero => rfl
  | succ k' ih => exact ih

theorem open_stays_open_under_successes (cfg : Config) (r k : Nat) :
    runEvents cfg (replicateEv k Event.success) (BreakerState.openState r) =
    BreakerState.openState r := by
  induction k with
  | zero => rfl
  | succ k' ih => exact ih

theorem closed_success_resets_failures (cfg : Config) (f : Nat) :
    stepBreaker cfg (BreakerState.closed f) Event.success = BreakerState.closed 0 :=
  rfl

theorem closed_tick_invariant (cfg : Config) (f : Nat) :
    stepBreaker cfg (BreakerState.closed f) Event.tick = BreakerState.closed f :=
  rfl

theorem halfOpen_failure_reopens (cfg : Config) :
    stepBreaker cfg BreakerState.halfOpen Event.failure =
    BreakerState.openState cfg.cooldown :=
  rfl

theorem halfOpen_success_closes (cfg : Config) :
    stepBreaker cfg BreakerState.halfOpen Event.success =
    BreakerState.closed 0 :=
  rfl

theorem halfOpen_tick_invariant (cfg : Config) :
    stepBreaker cfg BreakerState.halfOpen Event.tick = BreakerState.halfOpen :=
  rfl

-------------------------------------------------------------------------------
-- 2. Global reachability invariant
-------------------------------------------------------------------------------

theorem wellFormed_preserved (cfg : Config) (hpos : 0 < cfg.threshold)
    (st : BreakerState) (ev : Event) (hwf : WellFormed cfg st) :
    WellFormed cfg (stepBreaker cfg st ev) := by
  cases st with
  | closed f =>
    cases ev with
    | success => exact hpos
    | tick => exact hwf
    | failure =>
      unfold stepBreaker
      dsimp only
      cases hle : natLeBool cfg.threshold (f + 1) with
      | true => exact Nat.le_refl cfg.cooldown
      | false => exact (natLeBool_false_iff cfg.threshold (f + 1)).mp hle
  | openState r =>
    cases ev with
    | success => exact hwf
    | failure => exact hwf
    | tick =>
      cases r with
      | zero => trivial
      | succ r' => exact Nat.le_trans (Nat.le_succ r') hwf
  | halfOpen =>
    cases ev with
    | success => exact hpos
    | failure => exact Nat.le_refl cfg.cooldown
    | tick => trivial

/-- Every finite event trace preserves `WellFormed` whenever `0 < cfg.threshold`. -/
theorem wellFormed_trace_preserved (cfg : Config) (hpos : 0 < cfg.threshold)
    (evs : List Event) (st : BreakerState) (hwf : WellFormed cfg st) :
    WellFormed cfg (runEvents cfg evs st) := by
  induction evs generalizing st with
  | nil => exact hwf
  | cons ev rest ih => exact ih (stepBreaker cfg st ev) (wellFormed_preserved cfg hpos st ev hwf)

-------------------------------------------------------------------------------
-- 3. Exact trip threshold & cooldown recovery liveness
-------------------------------------------------------------------------------

/-- Strictly fewer than `cfg.threshold` consecutive failures from `closed f`
    keep the breaker closed with updated failure count `f + k`. -/
theorem fewer_failures_stay_closed (cfg : Config) (k f : Nat)
    (hlt : f + k < cfg.threshold) :
    runEvents cfg (replicateEv k Event.failure) (BreakerState.closed f) =
    BreakerState.closed (f + k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k' ih =>
    have hlt1 : f + 1 < cfg.threshold := by
      have hle : f + 1 ≤ f + (k' + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k')) f
      exact Nat.lt_of_le_of_lt hle hlt
    have hstep : stepBreaker cfg (BreakerState.closed f) Event.failure =
        BreakerState.closed (f + 1) := by
      unfold stepBreaker
      dsimp only
      have hf : natLeBool cfg.threshold (f + 1) = false :=
        (natLeBool_false_iff cfg.threshold (f + 1)).mpr hlt1
      rw [hf]
    change runEvents cfg (replicateEv k' Event.failure)
      (stepBreaker cfg (BreakerState.closed f) Event.failure) =
      BreakerState.closed (f + (k' + 1))
    rw [hstep]
    have hassoc : (f + 1) + k' = f + (k' + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k', ← Nat.add_assoc]
    have hlt' : (f + 1) + k' < cfg.threshold := by
      rw [hassoc]
      exact hlt
    rw [ih (f + 1) hlt', hassoc]

private theorem replicateEv_succ_right (k : Nat) (ev : Event) :
    replicateEv (k + 1) ev = replicateEv k ev ++ [ev] := by
  induction k with
  | zero => rfl
  | succ k' ih => exact congrArg (List.cons ev) ih

/-- Exact trip theorem: from `closed 0`, exactly `cfg.threshold` consecutive
    failures deterministically trip the breaker to `openState cfg.cooldown`. -/
theorem threshold_failures_trip_open (cfg : Config) (hpos : 0 < cfg.threshold) :
    runEvents cfg (replicateEv cfg.threshold Event.failure) (BreakerState.closed 0) =
    BreakerState.openState cfg.cooldown := by
  cases hth : cfg.threshold with
  | zero =>
    rw [hth] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)
  | succ t' =>
    rw [replicateEv_succ_right t' Event.failure, runEvents_append]
    have hlt : 0 + t' < cfg.threshold := by
      rw [Nat.zero_add, hth]
      exact Nat.lt_succ_self t'
    rw [fewer_failures_stay_closed cfg t' 0 hlt, Nat.zero_add]
    change stepBreaker cfg (BreakerState.closed t') Event.failure =
      BreakerState.openState cfg.cooldown
    unfold stepBreaker
    dsimp only
    have hle : natLeBool cfg.threshold (t' + 1) = true := by
      rw [hth]
      exact (natLeBool_true_iff (t' + 1) (t' + 1)).mpr (Nat.le_refl (t' + 1))
    rw [hle]

/-- Cooldown safety lower bound: `k ≤ r` ticks from `openState r` keep the
    breaker in `openState (r - k)` without opening prematurely to `halfOpen`. -/
theorem open_fewer_ticks_stay_open (cfg : Config) (k r : Nat) (hle : k ≤ r) :
    runEvents cfg (replicateEv k Event.tick) (BreakerState.openState r) =
    BreakerState.openState (r - k) := by
  induction k generalizing r with
  | zero => rfl
  | succ k' ih =>
    cases r with
    | zero => exact False.elim (Nat.not_succ_le_zero k' hle)
    | succ r' =>
      have hle' : k' ≤ r' := Nat.le_of_succ_le_succ hle
      have hsub : (r' + 1) - (k' + 1) = r' - k' := Nat.succ_sub_succ r' k'
      rw [hsub]
      exact ih r' hle'

/-- Any prefix of `k ≤ r` ticks from `openState r` still denies all requests. -/
theorem open_fewer_ticks_deny_requests (cfg : Config) (k r : Nat) (hle : k ≤ r) :
    allowsRequest (runEvents cfg (replicateEv k Event.tick) (BreakerState.openState r)) = false := by
  rw [open_fewer_ticks_stay_open cfg k r hle]
  rfl

/-- Cooldown tick countdown: `r + 1` ticks from `openState r` advance to `halfOpen`. -/
theorem open_ticks_to_halfOpen (cfg : Config) (r : Nat) :
    runEvents cfg (replicateEv (r + 1) Event.tick) (BreakerState.openState r) =
    BreakerState.halfOpen := by
  induction r with
  | zero => rfl
  | succ r' ih => exact ih

/-- Recovery liveness: after `cfg.cooldown + 1` ticks plus a successful probe,
    an open breaker returns cleanly to `closed 0`. -/
theorem open_cooldown_recovery_liveness (cfg : Config) :
    runEvents cfg (replicateEv (cfg.cooldown + 1) Event.tick ++ [Event.success])
      (BreakerState.openState cfg.cooldown) =
    BreakerState.closed 0 := by
  rw [runEvents_append, open_ticks_to_halfOpen]
  rfl

/-- Failed-probe reopen: if the probe after `cfg.cooldown + 1` ticks fails,
    the breaker immediately re-enters `openState cfg.cooldown`. -/
theorem open_cooldown_failed_probe_reopens (cfg : Config) :
    runEvents cfg (replicateEv (cfg.cooldown + 1) Event.tick ++ [Event.failure])
      (BreakerState.openState cfg.cooldown) =
    BreakerState.openState cfg.cooldown := by
  rw [runEvents_append, open_ticks_to_halfOpen]
  rfl

end HummblFormalization.CircuitBreakerExhibit
