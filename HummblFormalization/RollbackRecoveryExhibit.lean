import Init

/-!
# Rollback and recovery exhibit — reversibility admission (K9) and multi-gate re-engagement (K10)

Formalization exhibit for HUMMBL governance invariants **K9 (REVERSIBILITY /
P28 Rollback)** and **K10 (RECOVERY / P29 RecoveryVerifier)** (`MISSION.md`:
"governance *when stated as theorems*"). Models a durable-state mutation
admission gate requiring either a declared rollback path or explicit
irreversible risk acceptance, together with a halt/quarantine recovery state
machine requiring root-cause verification, collected evidence, and operator
approval before re-engagement.

## Main results

1. **Reversibility admission (K9 / P28)**:
   * `admitMutation_true_iff`: a mutation is admitted iff either
     `hasRollback = true` or (`irreversible = true ∧ riskAccepted = true`).
   * `mutation_blocked_without_rollback_or_risk_acceptance`: any mutation
     lacking both a rollback path and an explicit irreversible risk acceptance
     is denied.
   * `irreversible_without_risk_acceptance_blocked`: declaring a mutation
     irreversible without recorded risk acceptance is denied.
   * `rollback_path_admits` and `explicit_irreversible_risk_accepted_admits`:
     non-vacuity witnesses showing both authorized paths admit.
2. **Recovery verification & no self-resume (K10 / P29)**:
   * `canRecover_true_iff`: re-engagement requires all three independent
     preconditions (`rootCauseVerified`, `evidenceCollected`,
     `operatorApproved`).
   * `recovery_blocked_without_root_cause`, `recovery_blocked_without_evidence`,
     and `recovery_blocked_without_operator`: dropping any single gate keeps a
     halted or quarantined service locked in its current non-operational state
     (no self-resume).
   * `halted_stays_nonoperational_without_valid_recovery`: across any finite
     command trace containing no fully-verified recovery attempt, a halted or
     quarantined service never returns to `operational`.
   * `valid_recovery_restores_operational`: a fully verified recovery attempt
     cleanly restores `operational` (non-vacuity witness).

## What this is NOT

* Not a database transaction manager, distributed saga coordinator, or live
  snapshot/restore implementation in `hummbl-io/oss`.
* Not a proof that a declared rollback plan succeeds when executed at runtime.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.RollbackRecoveryExhibit

-------------------------------------------------------------------------------
-- 1. K9 Reversibility admission
-------------------------------------------------------------------------------

/-- Reversibility declaration attached to a governed durable-state mutation. -/
structure MutationSpec where
  hasRollback : Bool
  irreversible : Bool
  riskAccepted : Bool
  deriving DecidableEq, Repr

/-- Fail-closed K9 admission gate: admits iff a rollback path is declared OR
    irreversibility is explicitly paired with recorded risk acceptance. -/
def admitMutation (m : MutationSpec) : Bool :=
  m.hasRollback || (m.irreversible && m.riskAccepted)

theorem admitMutation_true_iff (m : MutationSpec) :
    admitMutation m = true ↔
      m.hasRollback = true ∨ (m.irreversible = true ∧ m.riskAccepted = true) := by
  cases m with
  | mk hr hi ha =>
    unfold admitMutation
    cases hr <;> cases hi <;> cases ha <;> decide

theorem mutation_blocked_without_rollback_or_risk_acceptance (m : MutationSpec)
    (hnoRb : m.hasRollback = false) (hnoAcc : m.riskAccepted = false) :
    admitMutation m = false := by
  cases m with
  | mk hr hi ha =>
    cases hnoRb
    cases hnoAcc
    unfold admitMutation
    cases hi <;> rfl

theorem irreversible_without_risk_acceptance_blocked :
    admitMutation ⟨false, true, false⟩ = false :=
  rfl

theorem rollback_path_admits (irr acc : Bool) :
    admitMutation ⟨true, irr, acc⟩ = true :=
  rfl

theorem explicit_irreversible_risk_accepted_admits :
    admitMutation ⟨false, true, true⟩ = true :=
  rfl

-------------------------------------------------------------------------------
-- 2. K10 Recovery verification & trace-level no self-resume
-------------------------------------------------------------------------------

/-- Operational lifecycle state of a governed service. -/
inductive ServiceState where
  | operational
  | halted
  | quarantined
  deriving DecidableEq, Repr

/-- Evidence bundle submitted for K10 re-engagement after halt or quarantine. -/
structure RecoveryPacket where
  rootCauseVerified : Bool
  evidenceCollected : Bool
  operatorApproved : Bool
  deriving DecidableEq, Repr

/-- Fail-closed K10 recovery predicate requiring all three independent checks. -/
def canRecover (pkt : RecoveryPacket) : Bool :=
  pkt.rootCauseVerified && pkt.evidenceCollected && pkt.operatorApproved

/-- Commands acting on the service lifecycle state machine. -/
inductive LifecycleCmd where
  | halt
  | quarantine
  | attemptRecovery (pkt : RecoveryPacket)
  deriving DecidableEq, Repr

/-- Single-step lifecycle transition enforcing K10 on every recovery attempt. -/
def stepLifecycle (st : ServiceState) : LifecycleCmd → ServiceState
  | .halt => .halted
  | .quarantine => .quarantined
  | .attemptRecovery pkt =>
    match st with
    | .operational => .operational
    | .halted => if canRecover pkt then .operational else .halted
    | .quarantined => if canRecover pkt then .operational else .quarantined

/-- Execute a finite list of lifecycle commands sequentially. -/
def runLifecycle : List LifecycleCmd → ServiceState → ServiceState
  | [], st => st
  | cmd :: rest, st => runLifecycle rest (stepLifecycle st cmd)

/-- Whether a command trace contains at least one fully-verified recovery packet. -/
def hasValidRecovery : List LifecycleCmd → Bool
  | [] => false
  | .halt :: rest => hasValidRecovery rest
  | .quarantine :: rest => hasValidRecovery rest
  | .attemptRecovery pkt :: rest => canRecover pkt || hasValidRecovery rest

theorem canRecover_true_iff (pkt : RecoveryPacket) :
    canRecover pkt = true ↔
      pkt.rootCauseVerified = true ∧
      pkt.evidenceCollected = true ∧
      pkt.operatorApproved = true := by
  cases pkt with
  | mk rc ev op =>
    unfold canRecover
    cases rc <;> cases ev <;> cases op <;> decide

theorem recovery_blocked_without_root_cause (st : ServiceState) (hne : st ≠ .operational)
    (ev op : Bool) :
    stepLifecycle st (.attemptRecovery ⟨false, ev, op⟩) = st := by
  cases st with
  | operational => exact False.elim (hne rfl)
  | halted => rfl
  | quarantined => rfl

theorem recovery_blocked_without_evidence (st : ServiceState) (hne : st ≠ .operational)
    (rc op : Bool) :
    stepLifecycle st (.attemptRecovery ⟨rc, false, op⟩) = st := by
  cases st with
  | operational => exact False.elim (hne rfl)
  | halted =>
    unfold stepLifecycle canRecover
    cases rc <;> rfl
  | quarantined =>
    unfold stepLifecycle canRecover
    cases rc <;> rfl

theorem recovery_blocked_without_operator (st : ServiceState) (hne : st ≠ .operational)
    (rc ev : Bool) :
    stepLifecycle st (.attemptRecovery ⟨rc, ev, false⟩) = st := by
  cases st with
  | operational => exact False.elim (hne rfl)
  | halted =>
    unfold stepLifecycle canRecover
    cases rc <;> cases ev <;> rfl
  | quarantined =>
    unfold stepLifecycle canRecover
    cases rc <;> cases ev <;> rfl

theorem valid_recovery_restores_operational (st : ServiceState) :
    stepLifecycle st (.attemptRecovery ⟨true, true, true⟩) = .operational := by
  cases st <;> rfl

/-- Trace-level K10 invariant: starting from a non-operational state (`halted` or
    `quarantined`), no trace lacking a fully-verified recovery packet can return
    the service to `operational`. -/
theorem halted_stays_nonoperational_without_valid_recovery
    (cmds : List LifecycleCmd) (st : ServiceState)
    (hnonop : st ≠ .operational) (hno : hasValidRecovery cmds = false) :
    runLifecycle cmds st ≠ .operational := by
  induction cmds generalizing st with
  | nil => exact hnonop
  | cons cmd rest ih =>
    cases cmd with
    | halt =>
      exact ih .halted (by decide) hno
    | quarantine =>
      exact ih .quarantined (by decide) hno
    | attemptRecovery pkt =>
      have hfail : canRecover pkt = false := by
        unfold hasValidRecovery at hno
        cases hc : canRecover pkt with
        | false => rfl
        | true =>
          rw [hc] at hno
          exact Bool.noConfusion hno
      have hrest : hasValidRecovery rest = false := by
        unfold hasValidRecovery at hno
        rw [hfail] at hno
        exact hno
      have hstay : stepLifecycle st (.attemptRecovery pkt) = st := by
        cases st with
        | operational => exact False.elim (hnonop rfl)
        | halted =>
          dsimp only [stepLifecycle]
          rw [hfail]
          rfl
        | quarantined =>
          dsimp only [stepLifecycle]
          rw [hfail]
          rfl
      change runLifecycle rest (stepLifecycle st (.attemptRecovery pkt)) ≠ .operational
      rw [hstay]
      exact ih st hnonop hrest

end HummblFormalization.RollbackRecoveryExhibit
