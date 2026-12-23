import Init

/-!
# Kill-switch exhibit — monotone escalation lattice, fail-closed gating, and dual-key recovery

Formalization exhibit for HUMMBL emergency-halt and kill-switch governance
(`MISSION.md`: "governance *when stated as theorems*"). Models a four-level
operational restriction lattice (`normal < haltNoncritical < haltAll <
emergency`), a three-tier action gating policy (`safetyCritical`, `readOnly`,
`mutating`), monotone `engage` escalation, and dual-key-gated `disengage`
recovery.

## Main results

1. **Four-level mode total order**: `modeLe` is reflexive, transitive,
   antisymmetric, and total (`modeLe_refl`, `modeLe_trans`, `modeLe_antisymm`,
   `modeLe_total`), with `emergency` as top element (`modeLe_emergency`) and
   `normal` as bottom element (`normal_modeLe`).
2. **Antitone fail-closed action gating**: escalating to a stricter mode never
   grants permissions that were previously denied (`actionAllowed_antitone_mode`);
   `normal` permits all tiers (`normal_allows_all`); `haltNoncritical` denies
   `mutating` (`haltNoncritical_denies_mutating`); `haltAll` denies `readOnly`
   and `mutating` (`haltAll_denies_readOnly`, `haltAll_denies_mutating`); and
   `emergency` denies every action tier (`emergency_denies_all`).
3. **Monotone sticky escalation**: `engage target` never lowers the active mode
   (`engage_monotone`) and always reaches at least `target`
   (`engage_reaches_target`); engaging `emergency` absorbs any state into
   `emergency` (`engage_emergency_absorbs`).
4. **Dual-key recovery & tamper resistance**: a `disengage` missing either
   `authorized = true` or `dualAck = true` is strictly a no-op
   (`unauth_disengage_noop`, `missing_dualAck_disengage_noop`), whereas a
   dual-authorized `disengage` transitions cleanly to `target`
   (`authorized_dualAck_disengage_sets`). Across any finite trace containing no
   dual-authorized `disengage` (`hasDualAuthDisengage cmds = false`), the mode
   can only remain equal or escalate (`no_unauth_downgrade_trace`), and an
   active `emergency` halt remains locked in `emergency` denying every action
   (`emergency_locked_without_dual_auth`, `emergency_denies_all_without_dual_auth`).

## What this is NOT

* Not a cryptographic signature checker, hardware e-stop controller, or live
  process-killing daemon.
* Not a claim that any sibling Python/shell kill-switch script compiles from
  this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.KillSwitchExhibit

-------------------------------------------------------------------------------
-- 1. Operational mode lattice & action gating
-------------------------------------------------------------------------------

/-- Ordered four-level kill-switch restriction modes. -/
inductive Mode where
  | normal
  | haltNoncritical
  | haltAll
  | emergency

/-- Severity rank embedding `Mode` strictly into `Nat`. -/
def modeRank : Mode → Nat
  | Mode.normal => 0
  | Mode.haltNoncritical => 1
  | Mode.haltAll => 2
  | Mode.emergency => 3

private def rankMode : Nat → Mode
  | 0 => Mode.normal
  | 1 => Mode.haltNoncritical
  | 2 => Mode.haltAll
  | _ => Mode.emergency

private theorem rankMode_modeRank (m : Mode) : rankMode (modeRank m) = m := by
  cases m <;> rfl

private theorem modeRank_inj {a b : Mode} (h : modeRank a = modeRank b) : a = b :=
  Eq.trans (rankMode_modeRank a).symm (Eq.trans (congrArg rankMode h) (rankMode_modeRank b))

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

/-- Restriction order: `a` is no stricter than `b`. -/
def modeLe (a b : Mode) : Prop :=
  modeRank a ≤ modeRank b

/-- Join (stricter) of two operational modes. -/
def modeMax (a b : Mode) : Mode :=
  match natLeBool (modeRank a) (modeRank b) with
  | true => b
  | false => a

/-- Action risk tiers subject to kill-switch gating. -/
inductive ActionTier where
  | safetyCritical
  | readOnly
  | mutating

/-- Fail-closed action admission predicate under a given kill-switch mode. -/
def actionAllowed : Mode → ActionTier → Bool
  | Mode.normal, ActionTier.safetyCritical => true
  | Mode.normal, ActionTier.readOnly => true
  | Mode.normal, ActionTier.mutating => true
  | Mode.haltNoncritical, ActionTier.safetyCritical => true
  | Mode.haltNoncritical, ActionTier.readOnly => true
  | Mode.haltNoncritical, ActionTier.mutating => false
  | Mode.haltAll, ActionTier.safetyCritical => true
  | Mode.haltAll, ActionTier.readOnly => false
  | Mode.haltAll, ActionTier.mutating => false
  | Mode.emergency, ActionTier.safetyCritical => false
  | Mode.emergency, ActionTier.readOnly => false
  | Mode.emergency, ActionTier.mutating => false

theorem modeLe_refl (m : Mode) : modeLe m m :=
  Nat.le_refl (modeRank m)

theorem modeLe_trans {a b c : Mode} (hab : modeLe a b) (hbc : modeLe b c) : modeLe a c :=
  Nat.le_trans hab hbc

theorem modeLe_antisymm {a b : Mode} (hab : modeLe a b) (hba : modeLe b a) : a = b :=
  modeRank_inj (Nat.le_antisymm hab hba)

theorem modeLe_total (a b : Mode) : modeLe a b ∨ modeLe b a := by
  cases h : natLeBool (modeRank a) (modeRank b) with
  | true => exact Or.inl ((natLeBool_true_iff _ _).mp h)
  | false => exact Or.inr (Nat.le_of_lt ((natLeBool_false_iff _ _).mp h))

theorem normal_modeLe (m : Mode) : modeLe Mode.normal m :=
  Nat.zero_le (modeRank m)

theorem modeLe_emergency (m : Mode) : modeLe m Mode.emergency := by
  cases m with
  | normal => exact Nat.zero_le 3
  | haltNoncritical => exact Nat.succ_le_succ (Nat.zero_le 2)
  | haltAll => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
  | emergency => exact Nat.le_refl 3

theorem modeMax_ge_left (a b : Mode) : modeLe a (modeMax a b) := by
  unfold modeMax
  cases h : natLeBool (modeRank a) (modeRank b) with
  | true => exact (natLeBool_true_iff _ _).mp h
  | false => exact modeLe_refl a

theorem modeMax_ge_right (a b : Mode) : modeLe b (modeMax a b) := by
  unfold modeMax
  cases h : natLeBool (modeRank a) (modeRank b) with
  | true => exact modeLe_refl b
  | false => exact Nat.le_of_lt ((natLeBool_false_iff _ _).mp h)

/-- Antitonicity of permission: any action permitted in a stricter mode `m₂` is
    already permitted in every weaker mode `m₁` (`modeLe m₁ m₂`). -/
theorem actionAllowed_antitone_mode {m₁ m₂ : Mode} (hle : modeLe m₁ m₂)
    (tier : ActionTier) (hallow : actionAllowed m₂ tier = true) :
    actionAllowed m₁ tier = true := by
  cases m₁ <;> cases m₂ <;> cases tier
  all_goals
    first
    | rfl
    | exact Bool.noConfusion hallow
    | exact False.elim (Nat.not_succ_le_zero _ hle)
    | exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hle))
    | exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle)))

/-- Monotonicity of denial: escalating from `m₁` to any stricter mode `m₂`
    (`modeLe m₁ m₂`) preserves every denial and can never unlock a denied action. -/
theorem actionDenied_monotone_mode {m₁ m₂ : Mode} (hle : modeLe m₁ m₂)
    (tier : ActionTier) (hdeny : actionAllowed m₁ tier = false) :
    actionAllowed m₂ tier = false := by
  cases h : actionAllowed m₂ tier with
  | false => rfl
  | true =>
    have hallow : actionAllowed m₁ tier = true := actionAllowed_antitone_mode hle tier h
    rw [hdeny] at hallow
    exact Bool.noConfusion hallow

theorem normal_allows_all (tier : ActionTier) :
    actionAllowed Mode.normal tier = true := by
  cases tier <;> rfl

theorem haltNoncritical_denies_mutating :
    actionAllowed Mode.haltNoncritical ActionTier.mutating = false :=
  rfl

theorem haltAll_denies_readOnly :
    actionAllowed Mode.haltAll ActionTier.readOnly = false :=
  rfl

theorem haltAll_denies_mutating :
    actionAllowed Mode.haltAll ActionTier.mutating = false :=
  rfl

theorem emergency_denies_all (tier : ActionTier) :
    actionAllowed Mode.emergency tier = false := by
  cases tier <;> rfl

-------------------------------------------------------------------------------
-- 2. Escalation commands, dual-key recovery, and tamper-resistant traces
-------------------------------------------------------------------------------

/-- Commands acting on the kill-switch state machine. -/
inductive SwitchCommand where
  | engage (target : Mode)
  | disengage (target : Mode) (authorized : Bool) (dualAck : Bool)

/-- Total deterministic single-step kill-switch transition. -/
def stepSwitch (m : Mode) : SwitchCommand → Mode
  | SwitchCommand.engage target => modeMax m target
  | SwitchCommand.disengage target true true => target
  | SwitchCommand.disengage _ true false => m
  | SwitchCommand.disengage _ false true => m
  | SwitchCommand.disengage _ false false => m

/-- Execute a finite list of kill-switch commands sequentially. -/
def runSwitch : List SwitchCommand → Mode → Mode
  | [], m => m
  | cmd :: rest, m => runSwitch rest (stepSwitch m cmd)

/-- Predicate indicating whether a trace contains any dual-authorized disengage. -/
def hasDualAuthDisengage : List SwitchCommand → Bool
  | [] => false
  | SwitchCommand.engage _ :: rest => hasDualAuthDisengage rest
  | SwitchCommand.disengage _ true true :: _ => true
  | SwitchCommand.disengage _ true false :: rest => hasDualAuthDisengage rest
  | SwitchCommand.disengage _ false true :: rest => hasDualAuthDisengage rest
  | SwitchCommand.disengage _ false false :: rest => hasDualAuthDisengage rest

theorem runSwitch_append (cmds₁ cmds₂ : List SwitchCommand) (m : Mode) :
    runSwitch (cmds₁ ++ cmds₂) m = runSwitch cmds₂ (runSwitch cmds₁ m) := by
  induction cmds₁ generalizing m with
  | nil => rfl
  | cons cmd rest ih => exact ih (stepSwitch m cmd)

theorem engage_monotone (m target : Mode) :
    modeLe m (stepSwitch m (SwitchCommand.engage target)) :=
  modeMax_ge_left m target

theorem engage_reaches_target (m target : Mode) :
    modeLe target (stepSwitch m (SwitchCommand.engage target)) :=
  modeMax_ge_right m target

theorem engage_emergency_absorbs (m : Mode) :
    stepSwitch m (SwitchCommand.engage Mode.emergency) = Mode.emergency :=
  modeLe_antisymm (modeLe_emergency _) (engage_reaches_target m Mode.emergency)

theorem unauth_disengage_noop (m target : Mode) (dualAck : Bool) :
    stepSwitch m (SwitchCommand.disengage target false dualAck) = m := by
  cases dualAck <;> rfl

theorem missing_dualAck_disengage_noop (m target : Mode) (authorized : Bool) :
    stepSwitch m (SwitchCommand.disengage target authorized false) = m := by
  cases authorized <;> rfl

theorem authorized_dualAck_disengage_sets (m target : Mode) :
    stepSwitch m (SwitchCommand.disengage target true true) = target :=
  rfl

/-- Without a dual-authorized `disengage`, no finite command trace can lower the
    active kill-switch restriction mode. -/
theorem no_unauth_downgrade_trace (cmds : List SwitchCommand) (m : Mode)
    (hno : hasDualAuthDisengage cmds = false) :
    modeLe m (runSwitch cmds m) := by
  induction cmds generalizing m with
  | nil => exact modeLe_refl m
  | cons cmd rest ih =>
    cases cmd with
    | engage target =>
      exact modeLe_trans (engage_monotone m target) (ih (stepSwitch m (SwitchCommand.engage target)) hno)
    | disengage target auth dual =>
      cases auth with
      | false =>
        cases dual with
        | false => exact ih m hno
        | true => exact ih m hno
      | true =>
        cases dual with
        | false =>
          have hstep : stepSwitch m (SwitchCommand.disengage target true false) = m := rfl
          change modeLe m (runSwitch rest (stepSwitch m (SwitchCommand.disengage target true false)))
          rw [hstep]
          exact ih m hno
        | true =>
          exact Bool.noConfusion hno

/-- Once in `emergency`, any trace lacking a dual-authorized `disengage` stays
    strictly locked in `emergency`. -/
theorem emergency_locked_without_dual_auth (cmds : List SwitchCommand)
    (hno : hasDualAuthDisengage cmds = false) :
    runSwitch cmds Mode.emergency = Mode.emergency :=
  modeLe_antisymm
    (modeLe_emergency (runSwitch cmds Mode.emergency))
    (no_unauth_downgrade_trace cmds Mode.emergency hno)

/-- Once in `emergency`, every action tier remains denied across any trace
    lacking a dual-authorized `disengage`. -/
theorem emergency_denies_all_without_dual_auth (cmds : List SwitchCommand)
    (hno : hasDualAuthDisengage cmds = false) (tier : ActionTier) :
    actionAllowed (runSwitch cmds Mode.emergency) tier = false := by
  rw [emergency_locked_without_dual_auth cmds hno]
  exact emergency_denies_all tier

end HummblFormalization.KillSwitchExhibit
