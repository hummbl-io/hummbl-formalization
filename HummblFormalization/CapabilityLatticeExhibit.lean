import Init

/-!
# Capability lattice exhibit — least-privilege restriction, revocation, and separation of duties

Formalization exhibit for HUMMBL capability-based access control and
separation-of-duties (SoD) governance (`MISSION.md`: "governance *when stated
as theorems*"). Models finite capability sets (`CapSet := List Nat`) under
extensional inclusion (`CapSubset`), policy intersection (`capInter`), union
(`capUnion`), complete revocation (`capRevoke`), and fail-closed
SoD-preserving grant (`safeGrant`).

## Main results

1. **Default-deny & extensional preorder**: `emptyCap` denies every capability
   (`emptyCap_denies_all`) and sits below every capability set
   (`emptyCap_subset`); `CapSubset` is reflexive and transitive
   (`capSubset_refl`, `capSubset_trans`).
2. **Meet/join lattice algebra**: `capInter` is characterized exactly by
   conjunction (`capInter_mem_iff`) and forms a greatest lower bound
   (`capInter_subset_left`, `capInter_subset_right`, `capInter_glb`);
   `capUnion` is characterized exactly by disjunction (`capUnion_mem_iff`) and
   forms a least upper bound (`capUnion_ge_left`, `capUnion_ge_right`,
   `capUnion_lub`).
3. **Complete non-collateral revocation**: `capRevoke c s` removes every
   occurrence of `c` (`capRevoke_removes`), leaves every distinct capability
   `x ≠ c` unchanged (`capRevoke_preserves_other`), and strictly narrows
   authority (`capRevoke_subset`).
4. **Separation-of-duties (SoD) safety**: `SeparationOfDuties a b s` (no
   principal simultaneously holds conflicting capabilities `a` and `b`) is
   downward-closed under `CapSubset` (`sod_antitone`), preserved by policy
   intersection (`capInter_preserves_sod`) and revocation
   (`capRevoke_preserves_sod`), and strictly preserved by fail-closed
   `safeGrant` (`safeGrant_preserves_sod`), which refuses to grant `b` whenever
   `a` is already held (`safeGrant_blocks_conflict`).

## What this is NOT

* Not an OS kernel capability subsystem (Linux capabilities / seL4 / Capsicum),
  OAuth2/OIDC token broker, or RBAC policy engine in Python/Go.
* Not a claim that any sibling IAM module compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CapabilityLatticeExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom equality & membership helpers
-------------------------------------------------------------------------------

/-- Structural equality on `Nat`, 4-arm exhaustive with zero axioms. -/
def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

private theorem natEq_refl (a : Nat) : natEq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

private theorem natEq_true_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ b' => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
    | succ b' =>
      exact ⟨fun h => congrArg Nat.succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.succ.inj h)⟩

private theorem natEq_false_iff (a b : Nat) : natEq a b = false ↔ a ≠ b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩
    | succ b' => exact ⟨fun _ h => Nat.noConfusion h, fun _ => rfl⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun _ h => Nat.noConfusion h, fun _ => rfl⟩
    | succ b' =>
      exact ⟨fun h heq => (ih b').mp h (Nat.succ.inj heq),
             fun h => (ih b').mpr (fun heq => h (congrArg Nat.succ heq))⟩

-------------------------------------------------------------------------------
-- 1. Capability sets, lattice operations, and revocation
-------------------------------------------------------------------------------

/-- Finite capability set represented by a list of numeric capability IDs. -/
abbrev CapSet := List Nat

/-- Default-deny empty capability set. -/
def emptyCap : CapSet := []

/-- Structural capability membership check, zero axioms. -/
def hasCap (c : Nat) : CapSet → Bool
  | [] => false
  | hd :: tl =>
    match natEq c hd with
    | true => true
    | false => hasCap c tl

/-- Extensional authority inclusion: every capability in `a` is held by `b`. -/
def CapSubset (a b : CapSet) : Prop :=
  ∀ c, hasCap c a = true → hasCap c b = true

/-- Policy intersection (attenuation): keep only capabilities also in `mask`. -/
def capInter : CapSet → CapSet → CapSet
  | [], _ => []
  | hd :: tl, mask =>
    match hasCap hd mask with
    | true => hd :: capInter tl mask
    | false => capInter tl mask

/-- Capability union (aggregation). -/
def capUnion (a b : CapSet) : CapSet :=
  a ++ b

/-- Complete revocation: remove all occurrences of capability `target`. -/
def capRevoke (target : Nat) : CapSet → CapSet
  | [] => []
  | hd :: tl =>
    match natEq target hd with
    | true => capRevoke target tl
    | false => hd :: capRevoke target tl

/-- Separation of duties: principal cannot simultaneously hold `a` and `b`. -/
def SeparationOfDuties (a b : Nat) (s : CapSet) : Prop :=
  ¬(hasCap a s = true ∧ hasCap b s = true)

/-- Fail-closed SoD-preserving grant: refuses to grant `c` if it would complete
    the forbidden pair `(a, b)` in `s`. -/
def safeGrant (a b : Nat) (s : CapSet) (c : Nat) : CapSet :=
  match natEq c a with
  | true =>
    match hasCap b s with
    | true => s
    | false =>
      match natEq a b with
      | true => s
      | false => c :: s
  | false =>
    match natEq c b with
    | true =>
      match hasCap a s with
      | true => s
      | false => c :: s
    | false => c :: s

theorem emptyCap_denies_all (c : Nat) : hasCap c emptyCap = false :=
  rfl

theorem emptyCap_subset (s : CapSet) : CapSubset emptyCap s := fun _ h =>
  Bool.noConfusion h

theorem capSubset_refl (s : CapSet) : CapSubset s s := fun _ h => h

theorem capSubset_trans {a b c : CapSet}
    (hab : CapSubset a b) (hbc : CapSubset b c) : CapSubset a c := fun x hx =>
  hbc x (hab x hx)

theorem capInter_mem_iff (c : Nat) (a b : CapSet) :
    hasCap c (capInter a b) = true ↔ hasCap c a = true ∧ hasCap c b = true := by
  induction a with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  | cons hd tl ih =>
    unfold capInter
    cases hm : hasCap hd b with
    | true =>
      dsimp only [hasCap]
      cases heq : natEq c hd with
      | true =>
        have hch : c = hd := (natEq_true_iff c hd).mp heq
        rw [hch]
        exact ⟨fun _ => ⟨rfl, hm⟩, fun _ => rfl⟩
      | false => exact ih
    | false =>
      dsimp only [hasCap]
      cases heq : natEq c hd with
      | true =>
        have hch : c = hd := (natEq_true_iff c hd).mp heq
        rw [hch] at ih ⊢
        constructor
        · intro htl
          exact ⟨rfl, (ih.mp htl).2⟩
        · intro hpair
          rw [hm] at hpair
          exact Bool.noConfusion hpair.2
      | false => exact ih

theorem capInter_subset_left (a b : CapSet) : CapSubset (capInter a b) a := fun c h =>
  ((capInter_mem_iff c a b).mp h).1

theorem capInter_subset_right (a b : CapSet) : CapSubset (capInter a b) b := fun c h =>
  ((capInter_mem_iff c a b).mp h).2

theorem capInter_glb {x a b : CapSet}
    (ha : CapSubset x a) (hb : CapSubset x b) : CapSubset x (capInter a b) := fun c h =>
  (capInter_mem_iff c a b).mpr ⟨ha c h, hb c h⟩

theorem capUnion_mem_iff (c : Nat) (a b : CapSet) :
    hasCap c (capUnion a b) = true ↔ hasCap c a = true ∨ hasCap c b = true := by
  unfold capUnion
  induction a with
  | nil =>
    exact ⟨fun h => Or.inr h, fun h => by
      cases h with
      | inl hf => exact Bool.noConfusion hf
      | inr hb => exact hb⟩
  | cons hd tl ih =>
    change hasCap c (hd :: (tl ++ b)) = true ↔
      (match natEq c hd with | true => true | false => hasCap c tl) = true ∨ hasCap c b = true
    dsimp only [hasCap]
    cases heq : natEq c hd with
    | true => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | false => exact ih

theorem capUnion_ge_left (a b : CapSet) : CapSubset a (capUnion a b) := fun c h =>
  (capUnion_mem_iff c a b).mpr (Or.inl h)

theorem capUnion_ge_right (a b : CapSet) : CapSubset b (capUnion a b) := fun c h =>
  (capUnion_mem_iff c a b).mpr (Or.inr h)

theorem capUnion_lub {a b x : CapSet}
    (ha : CapSubset a x) (hb : CapSubset b x) : CapSubset (capUnion a b) x := fun c h => by
  cases (capUnion_mem_iff c a b).mp h with
  | inl hca => exact ha c hca
  | inr hcb => exact hb c hcb

-------------------------------------------------------------------------------
-- 2. Complete non-collateral revocation
-------------------------------------------------------------------------------

theorem capRevoke_removes (target : Nat) (s : CapSet) :
    hasCap target (capRevoke target s) = false := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [capRevoke]
    cases heq : natEq target hd with
    | true => exact ih
    | false =>
      dsimp only [hasCap]
      rw [heq]
      exact ih

theorem capRevoke_preserves_other {x target : Nat} (hne : x ≠ target) (s : CapSet) :
    hasCap x (capRevoke target s) = hasCap x s := by
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [capRevoke]
    cases ht : natEq target hd with
    | true =>
      have hthd : target = hd := (natEq_true_iff target hd).mp ht
      have hxhd : x ≠ hd := fun h => hne (Eq.trans h hthd.symm)
      have hxf : natEq x hd = false := (natEq_false_iff x hd).mpr hxhd
      dsimp only [hasCap]
      rw [hxf]
      exact ih
    | false =>
      dsimp only [hasCap]
      cases natEq x hd with
      | true => rfl
      | false => exact ih

theorem capRevoke_subset (target : Nat) (s : CapSet) :
    CapSubset (capRevoke target s) s := fun c hc => by
  cases heq : natEq c target with
  | true =>
    have hct : c = target := (natEq_true_iff c target).mp heq
    rw [hct] at hc
    rw [capRevoke_removes target s] at hc
    exact Bool.noConfusion hc
  | false =>
    have hne : c ≠ target := (natEq_false_iff c target).mp heq
    rw [capRevoke_preserves_other hne s] at hc
    exact hc

-------------------------------------------------------------------------------
-- 3. Separation-of-duties (SoD) preservation & fail-closed granting
-------------------------------------------------------------------------------

theorem sod_antitone {a b : Nat} {s₁ s₂ : CapSet}
    (hsub : CapSubset s₁ s₂) (hsod : SeparationOfDuties a b s₂) :
    SeparationOfDuties a b s₁ := fun h =>
  hsod ⟨hsub a h.1, hsub b h.2⟩

theorem capInter_preserves_sod {a b : Nat} (s mask : CapSet)
    (hsod : SeparationOfDuties a b s) :
    SeparationOfDuties a b (capInter s mask) :=
  sod_antitone (capInter_subset_left s mask) hsod

theorem capRevoke_preserves_sod {a b : Nat} (target : Nat) (s : CapSet)
    (hsod : SeparationOfDuties a b s) :
    SeparationOfDuties a b (capRevoke target s) :=
  sod_antitone (capRevoke_subset target s) hsod

/-- Fail-closed `safeGrant` always preserves `SeparationOfDuties a b`. -/
theorem safeGrant_preserves_sod (a b : Nat) (s : CapSet) (c : Nat)
    (hsod : SeparationOfDuties a b s) :
    SeparationOfDuties a b (safeGrant a b s c) := by
  unfold safeGrant
  cases hca : natEq c a with
  | true =>
    have hc_eq_a : c = a := (natEq_true_iff c a).mp hca
    cases hb : hasCap b s with
    | true => exact hsod
    | false =>
      cases hab : natEq a b with
      | true => exact hsod
      | false =>
        intro hboth
        have hba : natEq b c = false := by
          have hne : b ≠ c := fun h =>
            (natEq_false_iff a b).mp hab (Eq.trans hc_eq_a.symm h.symm)
          exact (natEq_false_iff b c).mpr hne
        have hb_mem : hasCap b (c :: s) = true := hboth.2
        dsimp only [hasCap] at hb_mem
        rw [hba, hb] at hb_mem
        exact Bool.noConfusion hb_mem
  | false =>
    have hc_ne_a : c ≠ a := (natEq_false_iff c a).mp hca
    have ha_ne_c : natEq a c = false := (natEq_false_iff a c).mpr (fun h => hc_ne_a h.symm)
    cases hcb : natEq c b with
    | true =>
      cases ha : hasCap a s with
      | true => exact hsod
      | false =>
        intro hboth
        have ha_mem : hasCap a (c :: s) = true := hboth.1
        dsimp only [hasCap] at ha_mem
        rw [ha_ne_c, ha] at ha_mem
        exact Bool.noConfusion ha_mem
    | false =>
      have hc_ne_b : c ≠ b := (natEq_false_iff c b).mp hcb
      have hb_ne_c : natEq b c = false := (natEq_false_iff b c).mpr (fun h => hc_ne_b h.symm)
      intro hboth
      have ha_mem : hasCap a (c :: s) = true := hboth.1
      have hb_mem : hasCap b (c :: s) = true := hboth.2
      dsimp only [hasCap] at ha_mem hb_mem
      rw [ha_ne_c] at ha_mem
      rw [hb_ne_c] at hb_mem
      exact hsod ⟨ha_mem, hb_mem⟩

/-- If a principal already holds `a` (and satisfies `SeparationOfDuties a b s`),
    `safeGrant` refuses to grant conflicting capability `b`. -/
theorem safeGrant_blocks_conflict (a b : Nat) (s : CapSet)
    (ha : hasCap a s = true) (hsod : SeparationOfDuties a b s) :
    hasCap b (safeGrant a b s b) = false := by
  have hb_false : hasCap b s = false := by
    cases hb : hasCap b s with
    | false => rfl
    | true => exact False.elim (hsod ⟨ha, hb⟩)
  unfold safeGrant
  cases hba : natEq b a with
  | true =>
    have hbeq : b = a := (natEq_true_iff b a).mp hba
    rw [hbeq] at hb_false
    rw [ha] at hb_false
    exact Bool.noConfusion hb_false
  | false =>
    rw [natEq_refl b, ha]
    exact hb_false

end HummblFormalization.CapabilityLatticeExhibit
