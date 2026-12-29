/-
SPDX-License-Identifier: Apache-2.0
Copyright 2024-2026 HUMMBL

AshbyFiniteVariety: Init-only Lean 4 proof of Ashby's Law of Requisite Variety
via finite pigeonhole on `Fin d -> Fin k` (zero Mathlib, zero sorry, warningAsError).
Refs: FW-FV-ASHBY-IMPORT-01
-/

set_option warningAsError true

namespace HummblFormalization.AshbyFiniteVariety

/-- Finite pigeonhole principle on `Fin`: if `k < d`, no function `f : Fin d → Fin k`
    is injective (some two distinct disturbances collide under the regulator). -/
theorem fin_pigeonhole :
    ∀ {d k : Nat}, k < d → ∀ f : Fin d → Fin k,
      ∃ i j : Fin d, i ≠ j ∧ f i = f j := by
  intro d
  induction d with
  | zero =>
    intro k hk _
    omega
  | succ d ih =>
    intro k hk f
    cases k with
    | zero =>
      exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ d⟩)
    | succ k =>
      let last : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      let target : Fin (k + 1) := f last
      by_cases h_hit : ∃ i : Fin d, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = target
      · rcases h_hit with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
        intro heq
        have hv : i.val = d := congrArg Fin.val heq
        omega
      · -- Every `i < d` avoids `target`; compress codomain `Fin (k + 1) \ {target}` into `Fin k`.
        let g : Fin d → Fin k := fun i =>
          let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hlt : y.val < target.val then
            ⟨y.val, by omega⟩
          else
            ⟨y.val - 1, by
              have hne : y ≠ target := fun heq => h_hit ⟨i, heq⟩
              have hvne : y.val ≠ target.val := fun hv => hne (Fin.ext hv)
              omega⟩
        have hlt_dk : k < d := by omega
        rcases ih hlt_dk g with ⟨i, j, hij, hge⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
        · intro heq
          have hv : i.val = j.val := congrArg (fun x : Fin (d + 1) => x.val) heq
          exact hij (Fin.ext hv)
        · have hfi_ne : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ target := fun heq => h_hit ⟨i, heq⟩
          have hfj_ne : f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ target := fun heq => h_hit ⟨j, heq⟩
          have hi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ target.val :=
            fun hv => hfi_ne (Fin.ext hv)
          have hj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ target.val :=
            fun hv => hfj_ne (Fin.ext hv)
          have hgv : (g i).val = (g j).val := congrArg Fin.val hge
          simp only [g] at hgv
          split at hgv <;> split at hgv <;> simp only at hgv
          · exact Fin.ext hgv
          · omega
          · omega
          · exact Fin.ext (by omega)

/-- **Ashby's Law of Requisite Variety (Finite Regulator Theorem)**:
    If a regulator `r : Fin d → Fin k` uniquely distinguishes every disturbance
    (injective response assignment), then regulator variety `k` must be at least
    disturbance variety `d` (`d ≤ k`). -/
theorem requisite_variety_lower_bound
    {d k : Nat} (r : Fin d → Fin k)
    (h_inj : ∀ i j : Fin d, r i = r j → i = j) :
    d ≤ k := by
  by_cases h : k < d
  · rcases fin_pigeonhole h r with ⟨i, j, hij, heq⟩
    exact False.elim (hij (h_inj i j heq))
  · omega

/- Suppose the controller succeeds on every disturbance and each action
   reaches the target for at most one disturbance. The controller must
   then be injective. Outcomes away from the target may coincide. -/
example {d k : Nat} {O : Type}
    (outcome : Fin d → Fin k → O) (target : O)
    (sep : ∀ i j a, outcome i a = target → outcome j a = target → i = j)
    (ctrl : Fin d → Fin k)
    (success : ∀ i, outcome i (ctrl i) = target) : d ≤ k := by
  apply requisite_variety_lower_bound ctrl
  intro i j sameAction
  apply sep i j (ctrl i) (success i)
  rw [sameAction]
  exact success j

-- Without separation the same action can succeed twice.
example : ∃ (outcome : Fin 2 → Fin 1 → Bool) (ctrl : Fin 2 → Fin 1),
    ∀ i, outcome i (ctrl i) = true :=
  ⟨fun _ _ => true, fun _ => 0, fun _ => rfl⟩

-- Separation alone is vacuous when no action reaches the target.
example : ∃ outcome : Fin 2 → Fin 1 → Bool,
    (∀ i j a, outcome i a = true → outcome j a = true → i = j) ∧
    (∀ i a, outcome i a ≠ true) := by
  refine ⟨fun _ _ => false, ?_, ?_⟩
  · intro _ _ _ h
    contradiction
  · intro _ _ h
    contradiction

#print axioms fin_pigeonhole
#print axioms requisite_variety_lower_bound

end HummblFormalization.AshbyFiniteVariety
