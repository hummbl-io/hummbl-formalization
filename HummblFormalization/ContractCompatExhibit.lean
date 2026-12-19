import Init

/-!
# Contract compatibility exhibit — schema evolution preorder, breaking-change detection, and SemVer gating

Formalization exhibit for HUMMBL contract-schema governance and semantic
versioning (`MISSION.md`: "governance *when stated as theorems*"). Models
typed field specifications (`FieldSpec`), finite contract schemas
(`Schema := List FieldSpec`) with first-match lookup (`lookupField`), a
field-level compatibility relation (`CompatibleField`), schema-level
`BackwardCompatible`, and SemVer evolution gating (`ValidEvolution`).

## Main results

1. **Preorder on contract schemas**: `BackwardCompatible` is reflexive
   (`backwardCompatible_refl`) and transitive (`backwardCompatible_trans`), so
   multi-step backward-compatible schema migrations compose safely.
2. **Consumer & producer compatibility guarantees**: under
   `BackwardCompatible old new`, every field present in `old` remains present in
   `new` with the identical `FieldType` (`compatible_preserves_existing_field`),
   and every required field in `new` was already required with the identical
   type in `old` (`compatible_new_required_was_old_required`).
3. **Safe evolution constructors**: appending an optional field to a schema is
   always backward-compatible (`addOptionalField_compatible`), and relaxing an
   existing field from required to optional while preserving its type is always
   backward-compatible (`relaxField_compatible`).
4. **Exact breaking-change characterizations**: appending a fresh required field
   breaks compatibility (`addRequiredField_breaking`), removing any existing
   field breaks compatibility (`removeField_breaking`), changing an existing
   field's `FieldType` breaks compatibility (`changeFieldType_breaking`), and
   tightening an optional field to required breaks compatibility
   (`tightenOptionalToRequired_breaking`).
5. **SemVer major-bump enforcement**: `patch` and `minor` evolutions guarantee
   `BackwardCompatible` (`validEvolution_patch_compatible`,
   `validEvolution_minor_compatible`) and compose under transitivity
   (`validEvolution_nonMajor_trans`), whereas any breaking schema change under
   `ValidEvolution` strictly forces `bump = BumpKind.major`
   (`breakingChange_requires_major`).

## What this is NOT

* Not a full JSON Schema Draft 2020-12 validator, recursive subtyping engine, or
  wire-format serializer.
* Not a claim that any sibling Python validator in `hummbl-contracts` compiles
  from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.ContractCompatExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom equality helper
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
-- 1. Contract schema model & lookup lemmas
-------------------------------------------------------------------------------

/-- Primitive field types supported by a contract schema. -/
inductive FieldType where
  | tNat
  | tBool
  | tStr
  | tObj

/-- Specification of a single named (numeric ID) field in a contract schema. -/
structure FieldSpec where
  fieldId : Nat
  ftype : FieldType
  required : Bool

/-- Finite contract schema represented as a list of field specifications. -/
abbrev Schema := List FieldSpec

/-- First-match lookup of a field specification by `fieldId`. -/
def lookupField (id : Nat) : Schema → Option FieldSpec
  | [] => none
  | f :: rest =>
    match natEq id f.fieldId with
    | true => some f
    | false => lookupField id rest

private theorem lookupField_append_some {id : Nat} {s ext : Schema} {fo : FieldSpec}
    (h : lookupField id s = some fo) :
    lookupField id (s ++ ext) = some fo := by
  induction s with
  | nil => cases h
  | cons f rest ih =>
    dsimp only [lookupField] at h
    change (match natEq id f.fieldId with | true => some f | false => lookupField id (rest ++ ext)) =
      some fo
    cases heq : natEq id f.fieldId with
    | true =>
      rw [heq] at h
      exact h
    | false =>
      rw [heq] at h
      exact ih h

private theorem lookupField_append_none {id : Nat} {s ext : Schema}
    (h : lookupField id s = none) :
    lookupField id (s ++ ext) = lookupField id ext := by
  induction s with
  | nil => rfl
  | cons f rest ih =>
    dsimp only [lookupField] at h
    change (match natEq id f.fieldId with | true => some f | false => lookupField id (rest ++ ext)) =
      lookupField id ext
    cases heq : natEq id f.fieldId with
    | true =>
      rw [heq] at h
      cases h
    | false =>
      rw [heq] at h
      exact ih h

/-- Relax the `required` flag of the field matching `targetId` to `false`. -/
def relaxField (targetId : Nat) : Schema → Schema
  | [] => []
  | f :: rest =>
    match natEq targetId f.fieldId with
    | true => { f with required := false } :: relaxField targetId rest
    | false => f :: relaxField targetId rest

private theorem lookupField_relaxField_eq (id : Nat) (s : Schema) :
    match lookupField id s with
    | none => lookupField id (relaxField id s) = none
    | some f => lookupField id (relaxField id s) = some { f with required := false } := by
  induction s with
  | nil => rfl
  | cons f rest ih =>
    change match (match natEq id f.fieldId with | true => some f | false => lookupField id rest) with
      | none => lookupField id (relaxField id (f :: rest)) = none
      | some f' => lookupField id (relaxField id (f :: rest)) = some { f' with required := false }
    cases heq : natEq id f.fieldId with
    | true =>
      have hrel : relaxField id (f :: rest) = { f with required := false } :: relaxField id rest := by
        dsimp only [relaxField]
        rw [heq]
      rw [hrel]
      dsimp only [lookupField]
      rw [heq]
    | false =>
      have hrel : relaxField id (f :: rest) = f :: relaxField id rest := by
        dsimp only [relaxField]
        rw [heq]
      rw [hrel]
      have hstep : lookupField id (f :: relaxField id rest) = lookupField id (relaxField id rest) := by
        dsimp only [lookupField]
        rw [heq]
      rw [hstep]
      exact ih

private theorem lookupField_relaxField_ne {id targetId : Nat} (hne : id ≠ targetId) (s : Schema) :
    lookupField id (relaxField targetId s) = lookupField id s := by
  induction s with
  | nil => rfl
  | cons f rest ih =>
    unfold relaxField
    cases ht : natEq targetId f.fieldId with
    | true =>
      have htf : targetId = f.fieldId := (natEq_true_iff targetId f.fieldId).mp ht
      have hidf : id ≠ f.fieldId := fun h => hne (Eq.trans h htf.symm)
      have hfalse : natEq id f.fieldId = false := (natEq_false_iff id f.fieldId).mpr hidf
      dsimp only
      unfold lookupField
      dsimp only
      rw [hfalse]
      exact ih
    | false =>
      dsimp only
      unfold lookupField
      cases hid : natEq id f.fieldId with
      | true => rfl
      | false => exact ih

-------------------------------------------------------------------------------
-- 2. Backward compatibility preorder & consumer/producer guarantees
-------------------------------------------------------------------------------

/-- Field-level backward compatibility: same type, and not tightened from optional to required. -/
def CompatibleField (old new : FieldSpec) : Prop :=
  old.ftype = new.ftype ∧ (new.required = true → old.required = true)

/-- Schema-level backward compatibility:
    1. Every field in `old` remains in `new` with `CompatibleField`.
    2. Every newly introduced field in `new` is optional (`required = false`). -/
def BackwardCompatible (old new : Schema) : Prop :=
  (∀ id fo, lookupField id old = some fo →
    ∃ fn, lookupField id new = some fn ∧ CompatibleField fo fn) ∧
  (∀ id fn, lookupField id old = none → lookupField id new = some fn →
    fn.required = false)

theorem backwardCompatible_refl (s : Schema) : BackwardCompatible s s := by
  constructor
  · intro id fo h
    exact ⟨fo, h, rfl, fun hr => hr⟩
  · intro id fn hnone hsome
    rw [hnone] at hsome
    cases hsome

theorem backwardCompatible_trans {s₁ s₂ s₃ : Schema}
    (h12 : BackwardCompatible s₁ s₂) (h23 : BackwardCompatible s₂ s₃) :
    BackwardCompatible s₁ s₃ := by
  constructor
  · intro id f1 h1
    cases h12.1 id f1 h1 with
    | intro f2 hf2 =>
      cases h23.1 id f2 hf2.1 with
      | intro f3 hf3 =>
        exact ⟨f3, hf3.1,
          Eq.trans hf2.2.1 hf3.2.1,
          fun hr3 => hf2.2.2 (hf3.2.2 hr3)⟩
  · intro id f3 h1none h3some
    cases h2 : lookupField id s₂ with
    | none => exact h23.2 id f3 h2 h3some
    | some f2 =>
      have hf2opt : f2.required = false := h12.2 id f2 h1none h2
      cases h23.1 id f2 h2 with
      | intro f3' hf3' =>
        have heq : f3' = f3 := Option.some.inj (Eq.trans hf3'.1.symm h3some)
        rw [heq] at hf3'
        cases hr3 : f3.required with
        | false => rfl
        | true =>
          have hr2 : f2.required = true := hf3'.2.2 hr3
          rw [hf2opt] at hr2
          exact Bool.noConfusion hr2

theorem compatible_preserves_existing_field {old new : Schema}
    (hcompat : BackwardCompatible old new) {id : Nat} {fo : FieldSpec}
    (h : lookupField id old = some fo) :
    ∃ fn, lookupField id new = some fn ∧ fn.ftype = fo.ftype := by
  cases hcompat.1 id fo h with
  | intro fn hfn => exact ⟨fn, hfn.1, hfn.2.1.symm⟩

theorem compatible_new_required_was_old_required {old new : Schema}
    (hcompat : BackwardCompatible old new) {id : Nat} {fn : FieldSpec}
    (hnew : lookupField id new = some fn) (hreq : fn.required = true) :
    ∃ fo, lookupField id old = some fo ∧ fo.required = true ∧ fo.ftype = fn.ftype := by
  cases hold : lookupField id old with
  | none =>
    have hopt : fn.required = false := hcompat.2 id fn hold hnew
    rw [hopt] at hreq
    exact Bool.noConfusion hreq
  | some fo =>
    cases hcompat.1 id fo hold with
    | intro fn' hfn' =>
      have heq : fn' = fn := Option.some.inj (Eq.trans hfn'.1.symm hnew)
      rw [heq] at hfn'
      exact ⟨fo, rfl, hfn'.2.2 hreq, hfn'.2.1⟩

-------------------------------------------------------------------------------
-- 3. Safe evolutions & exact breaking-change characterizations
-------------------------------------------------------------------------------

/-- Appending an optional field to a schema is always backward-compatible. -/
theorem addOptionalField_compatible (s : Schema) (f : FieldSpec)
    (hopt : f.required = false) :
    BackwardCompatible s (s ++ [f]) := by
  constructor
  · intro id fo h
    exact ⟨fo, lookupField_append_some h, rfl, fun hr => hr⟩
  · intro id fn hnone hsome
    rw [lookupField_append_none hnone] at hsome
    unfold lookupField at hsome
    cases heq : natEq id f.fieldId with
    | true =>
      rw [heq] at hsome
      have hfn : fn = f := (Option.some.inj hsome).symm
      rw [hfn]
      exact hopt
    | false =>
      rw [heq] at hsome
      cases hsome

/-- Relaxing any field from required to optional preserves backward compatibility. -/
theorem relaxField_compatible (targetId : Nat) (s : Schema) :
    BackwardCompatible s (relaxField targetId s) := by
  constructor
  · intro id fo h
    cases heq : natEq id targetId with
    | true =>
      have hid : id = targetId := (natEq_true_iff id targetId).mp heq
      rw [hid]
      rw [hid] at h
      have hrel := lookupField_relaxField_eq targetId s
      rw [h] at hrel
      exact ⟨{ fo with required := false }, hrel, rfl, fun hr => Bool.noConfusion hr⟩
    | false =>
      have hne : id ≠ targetId := (natEq_false_iff id targetId).mp heq
      exact ⟨fo, Eq.trans (lookupField_relaxField_ne hne s) h, rfl, fun hr => hr⟩
  · intro id fn hnone hsome
    cases heq : natEq id targetId with
    | true =>
      have hid : id = targetId := (natEq_true_iff id targetId).mp heq
      rw [hid] at hnone hsome
      have hrel := lookupField_relaxField_eq targetId s
      rw [hnone] at hrel
      rw [hrel] at hsome
      cases hsome
    | false =>
      have hne : id ≠ targetId := (natEq_false_iff id targetId).mp heq
      rw [lookupField_relaxField_ne hne s, hnone] at hsome
      cases hsome

/-- Appending a fresh required field strictly breaks backward compatibility. -/
theorem addRequiredField_breaking (s : Schema) (f : FieldSpec)
    (hfresh : lookupField f.fieldId s = none) (hreq : f.required = true) :
    ¬ BackwardCompatible s (s ++ [f]) := by
  intro hcompat
  have hnew : lookupField f.fieldId (s ++ [f]) = some f := by
    rw [lookupField_append_none hfresh]
    unfold lookupField
    rw [natEq_refl f.fieldId]
  have hopt : f.required = false := hcompat.2 f.fieldId f hfresh hnew
  rw [hopt] at hreq
  exact Bool.noConfusion hreq

/-- Removing any field present in `old` strictly breaks backward compatibility. -/
theorem removeField_breaking {old new : Schema} {id : Nat} {fo : FieldSpec}
    (hold : lookupField id old = some fo) (hnew : lookupField id new = none) :
    ¬ BackwardCompatible old new := by
  intro hcompat
  cases hcompat.1 id fo hold with
  | intro fn hfn =>
    rw [hnew] at hfn
    cases hfn.1

/-- Changing an existing field's `FieldType` strictly breaks backward compatibility. -/
theorem changeFieldType_breaking {old new : Schema} {id : Nat} {fo fn : FieldSpec}
    (hold : lookupField id old = some fo) (hnew : lookupField id new = some fn)
    (htype : fo.ftype ≠ fn.ftype) :
    ¬ BackwardCompatible old new := by
  intro hcompat
  cases hcompat.1 id fo hold with
  | intro fn' hfn' =>
    have heq : fn' = fn := Option.some.inj (Eq.trans hfn'.1.symm hnew)
    rw [heq] at hfn'
    exact htype hfn'.2.1

/-- Tightening an existing optional field to required strictly breaks backward compatibility. -/
theorem tightenOptionalToRequired_breaking {old new : Schema} {id : Nat} {fo fn : FieldSpec}
    (hold : lookupField id old = some fo) (hnew : lookupField id new = some fn)
    (hopt : fo.required = false) (hreq : fn.required = true) :
    ¬ BackwardCompatible old new := by
  intro hcompat
  cases hcompat.1 id fo hold with
  | intro fn' hfn' =>
    have heq : fn' = fn := Option.some.inj (Eq.trans hfn'.1.symm hnew)
    rw [heq] at hfn'
    have htr : fo.required = true := hfn'.2.2 hreq
    rw [hopt] at htr
    exact Bool.noConfusion htr

-------------------------------------------------------------------------------
-- 4. SemVer bump discipline & major-version enforcement
-------------------------------------------------------------------------------

/-- Semantic version release increment categories. -/
inductive BumpKind where
  | patch
  | minor
  | major

/-- Valid contract evolution rule under SemVer: `patch` and `minor` require
    `BackwardCompatible`; only `major` permits breaking changes. -/
def ValidEvolution : BumpKind → Schema → Schema → Prop
  | BumpKind.patch, old, new => BackwardCompatible old new
  | BumpKind.minor, old, new => BackwardCompatible old new
  | BumpKind.major, _, _ => True

theorem validEvolution_patch_compatible {old new : Schema}
    (h : ValidEvolution BumpKind.patch old new) : BackwardCompatible old new :=
  h

theorem validEvolution_minor_compatible {old new : Schema}
    (h : ValidEvolution BumpKind.minor old new) : BackwardCompatible old new :=
  h

theorem validEvolution_nonMajor_trans {b₁ b₂ : BumpKind} {s₁ s₂ s₃ : Schema}
    (hb₁ : b₁ ≠ BumpKind.major) (hb₂ : b₂ ≠ BumpKind.major)
    (h12 : ValidEvolution b₁ s₁ s₂) (h23 : ValidEvolution b₂ s₂ s₃) :
    BackwardCompatible s₁ s₃ := by
  have hc12 : BackwardCompatible s₁ s₂ := by
    cases b₁ with
    | patch => exact h12
    | minor => exact h12
    | major => exact False.elim (hb₁ rfl)
  have hc23 : BackwardCompatible s₂ s₃ := by
    cases b₂ with
    | patch => exact h23
    | minor => exact h23
    | major => exact False.elim (hb₂ rfl)
  exact backwardCompatible_trans hc12 hc23

/-- SemVer enforcement: any breaking contract change admitted under
    `ValidEvolution` strictly forces a `major` version bump. -/
theorem breakingChange_requires_major {bump : BumpKind} {old new : Schema}
    (hbreak : ¬ BackwardCompatible old new)
    (hvalid : ValidEvolution bump old new) :
    bump = BumpKind.major := by
  cases bump with
  | patch => exact False.elim (hbreak hvalid)
  | minor => exact False.elim (hbreak hvalid)
  | major => rfl

end HummblFormalization.ContractCompatExhibit
