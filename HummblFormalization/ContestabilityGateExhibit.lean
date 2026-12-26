import Init

/-!
# Contestability gate exhibit — human review gating, evidence-backed suspension, and deadline monotonicity (D6)

Formalization exhibit for HUMMBL doctrine invariant **D6 (CONTESTABILITY /
P31 Contestability, P53 HumanReviewGate, P54 ContestationHandler)**
(`MISSION.md`: "governance *when stated as theorems*"). Models a decision
lifecycle where solely-automated decisions cannot activate effects before
human review, affected parties can contest active decisions only with
non-empty evidence (rejecting bare flags), valid contestation suspends
effects until human resolution completes, and statutory review deadlines are
monotone in elapsed time.

## Main results

1. **Pre-decision human review gating (P53)**:
   * `effectsActive_only_when_active_or_upheld`: effects are permitted iff the
     decision is in `active` or `upheld`.
   * `pending_decision_blocks_effects`: a solely-automated decision initialized
     in `pendingReview` has `effectsActive = false`.
   * `unapproved_cannot_activate`: without human approval (`humanApprove`), a
     `pendingReview` decision never activates effects across any trace.
2. **Evidence-backed contestation & suspension (D6 / P31 / P54)**:
   * `bare_flag_rejected`: submitting a contestation with `hasEvidence = false`
     is strictly a no-op (cannot suspend an `active` decision).
   * `evidenced_contestation_suspends`: submitting a contestation with
     `hasEvidence = true` transitions `active` to `suspended`, immediately
     blocking effects (`effectsActive = false`).
   * `suspended_blocks_effects_until_human_resolution`: across any finite
     command trace lacking a human resolution (`resolveUphold` /
     `resolveOverturn`), a `suspended` decision stays `suspended` with
     `effectsActive = false`.
   * `overturned_is_terminal`: once overturned by human review, effects remain
     permanently disabled across every subsequent command trace.
3. **Statutory deadline monotonicity (Art. 12 / P54)**:
   * `deadline_monotone`: if `elapsed₁ ≤ elapsed₂` and `elapsed₂ ≤ limit`,
     then `elapsed₁ ≤ limit`; conversely, once a review exceeds `limit`, no
     later timestamp returns it within deadline (`expired_stays_expired`).

## What this is NOT

* Not legal advice or a compliance certificate under GDPR Art. 12 / 21 / 22(3).
* Not a formalization of evidence quality, human reviewer competence, or
  CapabilityFence runtime bindings in `hummbl-io/oss`.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.ContestabilityGateExhibit

-------------------------------------------------------------------------------
-- 1. Decision lifecycle & effect gating
-------------------------------------------------------------------------------

/-- Lifecycle status of an automated decision subject to D6 contestability. -/
inductive DecisionStatus where
  | pendingReview
  | active
  | suspended
  | upheld
  | overturned
  deriving DecidableEq, Repr

/-- Whether the decision's downstream effects are permitted to take effect. -/
def effectsActive : DecisionStatus → Bool
  | .pendingReview => false
  | .active => true
  | .suspended => false
  | .upheld => true
  | .overturned => false

/-- Commands acting on a D6 contestable decision. -/
inductive ContestCmd where
  | humanApprove
  | contest (hasEvidence : Bool)
  | resolveUphold
  | resolveOverturn
  deriving DecidableEq, Repr

/-- Single-step D6 transition enforcing pre-decision review, evidence-required
    contestation, effect suspension, and terminal overturn. -/
def stepDecision (st : DecisionStatus) : ContestCmd → DecisionStatus
  | .humanApprove =>
    match st with
    | .pendingReview => .active
    | other => other
  | .contest hasEvidence =>
    match st, hasEvidence with
    | .active, true => .suspended
    | other, _ => other
  | .resolveUphold =>
    match st with
    | .suspended => .upheld
    | other => other
  | .resolveOverturn =>
    match st with
    | .suspended => .overturned
    | .pendingReview => .overturned
    | other => other

/-- Execute a finite command trace sequentially. -/
def runDecision : List ContestCmd → DecisionStatus → DecisionStatus
  | [], st => st
  | cmd :: rest, st => runDecision rest (stepDecision st cmd)

/-- Whether a trace contains a human pre-decision approval command. -/
def hasHumanApprove : List ContestCmd → Bool
  | [] => false
  | .humanApprove :: _ => true
  | _ :: rest => hasHumanApprove rest

/-- Whether a trace contains a human contestation resolution command. -/
def hasHumanResolution : List ContestCmd → Bool
  | [] => false
  | .resolveUphold :: _ => true
  | .resolveOverturn :: _ => true
  | _ :: rest => hasHumanResolution rest

theorem effectsActive_only_when_active_or_upheld (st : DecisionStatus) :
    effectsActive st = true ↔ st = .active ∨ st = .upheld := by
  cases st <;> decide

theorem pending_decision_blocks_effects :
    effectsActive .pendingReview = false :=
  rfl

theorem bare_flag_rejected (st : DecisionStatus) :
    stepDecision st (.contest false) = st := by
  cases st <;> rfl

theorem evidenced_contestation_suspends :
    stepDecision .active (.contest true) = .suspended ∧
    effectsActive (stepDecision .active (.contest true)) = false :=
  ⟨rfl, rfl⟩

/-- Without `humanApprove`, a decision initialized in `pendingReview` never
    reaches an effect-active state across any command trace. -/
theorem unapproved_cannot_activate (cmds : List ContestCmd)
    (hno : hasHumanApprove cmds = false) :
    effectsActive (runDecision cmds .pendingReview) = false := by
  have haux : ∀ (cs : List ContestCmd) (st : DecisionStatus),
      (st = .pendingReview ∨ st = .overturned) →
      hasHumanApprove cs = false →
      runDecision cs st = .pendingReview ∨ runDecision cs st = .overturned := by
    intro cs
    induction cs with
    | nil =>
      intro st hst _
      exact hst
    | cons cmd rest ih =>
      intro st hst hna
      cases cmd with
      | humanApprove => exact Bool.noConfusion hna
      | contest ev =>
        cases hst with
        | inl hp =>
          rw [hp]
          exact ih .pendingReview (Or.inl rfl) hna
        | inr ho =>
          rw [ho]
          exact ih .overturned (Or.inr rfl) hna
      | resolveUphold =>
        cases hst with
        | inl hp =>
          rw [hp]
          exact ih .pendingReview (Or.inl rfl) hna
        | inr ho =>
          rw [ho]
          exact ih .overturned (Or.inr rfl) hna
      | resolveOverturn =>
        cases hst with
        | inl hp =>
          rw [hp]
          exact ih .overturned (Or.inr rfl) hna
        | inr ho =>
          rw [ho]
          exact ih .overturned (Or.inr rfl) hna
  cases haux cmds .pendingReview (Or.inl rfl) hno with
  | inl hp => rw [hp]; rfl
  | inr ho => rw [ho]; rfl

/-- While a decision is `suspended`, no trace lacking a human resolution
    (`resolveUphold` or `resolveOverturn`) can leave `suspended` or re-enable
    downstream effects. -/
theorem suspended_blocks_effects_until_human_resolution (cmds : List ContestCmd)
    (hno : hasHumanResolution cmds = false) :
    runDecision cmds .suspended = .suspended ∧
    effectsActive (runDecision cmds .suspended) = false := by
  have hstay : runDecision cmds .suspended = .suspended := by
    induction cmds with
    | nil => rfl
    | cons cmd rest ih =>
      cases cmd with
      | humanApprove => exact ih hno
      | contest ev =>
        cases ev <;> exact ih hno
      | resolveUphold => exact Bool.noConfusion hno
      | resolveOverturn => exact Bool.noConfusion hno
  exact ⟨hstay, by rw [hstay]; rfl⟩

/-- Terminal overturn: once overturned by human review, no subsequent command
    trace can restore `effectsActive`. -/
theorem overturned_is_terminal (cmds : List ContestCmd) :
    runDecision cmds .overturned = .overturned ∧
    effectsActive (runDecision cmds .overturned) = false := by
  have hstay : runDecision cmds .overturned = .overturned := by
    induction cmds with
    | nil => rfl
    | cons cmd rest ih =>
      cases cmd with
      | humanApprove => exact ih
      | contest ev => cases ev <;> exact ih
      | resolveUphold => exact ih
      | resolveOverturn => exact ih
  exact ⟨hstay, by rw [hstay]; rfl⟩

-------------------------------------------------------------------------------
-- 2. Statutory deadline monotonicity
-------------------------------------------------------------------------------

/-- Check whether elapsed time remains within the statutory response deadline. -/
def withinDeadline (limit elapsed : Nat) : Bool :=
  decide (elapsed ≤ limit)

theorem withinDeadline_true_iff (limit elapsed : Nat) :
    withinDeadline limit elapsed = true ↔ elapsed ≤ limit := by
  unfold withinDeadline
  exact decide_eq_true_iff

theorem deadline_monotone (limit t₁ t₂ : Nat) (hle : t₁ ≤ t₂)
    (hok : withinDeadline limit t₂ = true) :
    withinDeadline limit t₁ = true := by
  rw [withinDeadline_true_iff] at hok ⊢
  exact Nat.le_trans hle hok

theorem expired_stays_expired (limit t₁ t₂ : Nat) (hle : t₁ ≤ t₂)
    (hexp : withinDeadline limit t₁ = false) :
    withinDeadline limit t₂ = false := by
  cases h : withinDeadline limit t₂ with
  | false => rfl
  | true =>
    have h1 := deadline_monotone limit t₁ t₂ hle h
    rw [hexp] at h1
    exact Bool.noConfusion h1

end HummblFormalization.ContestabilityGateExhibit
