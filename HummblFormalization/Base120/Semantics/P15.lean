import Init
import HummblFormalization.Logic
import HummblFormalization.Logic.MinimalLogic

/-!
# Base120 P15 Semantics — Assumption Surfacing

Deepened formal semantics for Base120 **P15 (Assumption Surfacing)** following
the proposed eight-point acceptance rule in
`docs/research/2026-12-23-base120-model-semantics-prior-art.md` section 3.
This file sits beside the untouched
breadth-wave stub `HummblFormalization/Base120_P15.lean`, linked via
`parent_ids: ["base120-p15-defined"]`.

## Binding (Point 1)

* **Public definition** (Base120 registry v1.0.0, <https://hummbl-base120.pages.dev/>,
  checked 2026-12-23): *"Explicitly identify and document beliefs underlying
  plans or models."*
* **Source hashes** (`hummbl-io/base120` commit `98a8c99`):
  - `Base120_Canonical_Model_Registry.yaml` — git blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
  - `base120/operators/p/p15.py` — git blob `6242fc2ed998d3bea238c5db0bd67c75fb8fa8be`
* **Operator reading:** a plan is a premise list `Γ` with conclusion `φ` in
  `HummblFormalization.Logic`. An assumption `a` is `LoadBearing` when `Γ`
  derives `φ` and `without Γ a` does not — tracking step 4 (identify
  load-bearing assumptions) and pitfall 2 (treating load-bearing and cosmetic
  assumptions alike).

## Main results (Points 2–5)

* **Carrier:** propositional derivations `Derivation Γ φ`, `without Γ a`,
  `LoadBearing Γ a φ`, Boolean valuations `Satisfies v Δ`.
* **Success theorems (general):**
  - `loadBearing_of_countermodel`: a derivation `Derivation Γ φ` together with
    a valuation satisfying `without Γ a` while falsifying `φ` certifies
    `LoadBearing Γ a φ`.
  - `countermodel_falsifies_assumption`: in every certifying countermodel, `a`
    itself evaluates to `false`. The converse fails. A valuation can make
    `a` false while satisfying both the remaining premises and the goal.
  - `surface_iff`: surfacing an assumption (`a :: Γ ⊢ φ ↔ Γ ⊢ a → φ`) is
    deductively lossless.
* **Needed-hypothesis witnesses (Point 5):**
  - `cosmetic_assumption_not_loadBearing` (concrete witness): dropping the
    countermodel hypothesis admits a cosmetic assumption `a` in `[a, b] ⊢ b`
    that is NOT load-bearing.
  - `underivable_plan_not_loadBearing` (concrete witness): dropping the
    derivation hypothesis leaves a countermodel for `without [a] a` without
    making `a` load-bearing for `b`.
* **Limits & pitfalls:**
  - `surfacing_is_not_testing` (concrete worked example): `a → b` holds when
    `a` and `b` are both `false` — surfacing an assumption does not test it.
  - `boolean_test_incomplete` (concrete worked example in minimal logic): in
    `[a, ¬¬a] ⊢ a`, `a` is load-bearing because minimal logic cannot derive `a`
    from `¬¬a`, yet no Boolean countermodel exists to detect it.
  - `joint_premises_missed_by_single_removal` (concrete worked example):
    single-premise removal (`LoadBearing`) misses premises that are needed
    jointly — in `[a, a ∧ a] ⊢ a`, neither premise is `LoadBearing` on its own
    even though `a` is not derivable from `[]`.

## What this is NOT (Points 6 & 8)

* Removing one premise at a time (`LoadBearing`) only detects individually
  necessary premises; it misses redundant pairs or sets of premises that are
  needed jointly (witnessed by `joint_premises_missed_by_single_removal`).
* Uses this repository's minimal propositional calculus (`Logic`); every
  premise in `Γ` is already syntactically explicit, so discovering unstated or
  tacit assumptions (`p15.py` step 1 and pitfall 1 "listing only the
  assumptions you are already aware of") is not modelled.
* Unformalized `p15.py` steps and pitfalls: classifying assumptions as tested,
  untested, or untestable (steps 2–3), designing empirical tests for
  load-bearing untested assumptions (step 5), pitfall 3 (marking an assumption
  "tested" without checking test quality), and pitfall 4 (surfacing once and
  never revisiting as the plan evolves).
* `surfacing_is_not_testing`, `example_loadBearing`, `boolean_test_incomplete`,
  `joint_premises_missed_by_single_removal`,
  `cosmetic_assumption_not_loadBearing`, and `underivable_plan_not_loadBearing`
  are concrete worked examples.
* **No benefit claim:** these theorems characterize one formal reading of P15;
  they make no empirical claim that applying P15 improves decisions.
* Init-only (+ `Logic` and `Logic.MinimalLogic`, no Mathlib). No `sorry`,
  `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace HummblFormalization.Base120.Semantics.P15

open HummblFormalization.Logic

/-- The plan with every syntactic copy of `a` removed. -/
def without (Γ : List Formula) (a : Formula) : List Formula :=
  Γ.filter (fun ψ => decide (ψ ≠ a))

/-- `a` is load-bearing for `φ` in plan `Γ`. -/
def LoadBearing (Γ : List Formula) (a φ : Formula) : Prop :=
  Derivation Γ φ ∧ ¬ Derivation (without Γ a) φ

/-- Soundness contrapositive: a countermodel blocks derivability. -/
theorem not_derivable_of_countermodel {Δ : List Formula} {φ : Formula} {v : Valuation}
    (hv : Satisfies v Δ) (hφ : eval v φ = false) : ¬ Derivation Δ φ := by
  intro h
  have := derivation_sound h v hv
  rw [hφ] at this
  exact absurd this (by decide)

/-- Success theorem (general): a derivation plus one countermodel for the
    reduced plan certifies `LoadBearing Γ a φ`. -/
theorem loadBearing_of_countermodel {Γ : List Formula} {a φ : Formula} {v : Valuation}
    (hd : Derivation Γ φ) (hv : Satisfies v (without Γ a)) (hφ : eval v φ = false) :
    LoadBearing Γ a φ :=
  ⟨hd, not_derivable_of_countermodel hv hφ⟩

theorem satisfies_of_without {Γ : List Formula} {a : Formula} {v : Valuation}
    (hv : Satisfies v (without Γ a)) (ha : eval v a = true) : Satisfies v Γ := by
  intro ψ hψ
  by_cases h : ψ = a
  · subst h; exact ha
  · exact hv ψ (List.mem_filter.mpr ⟨hψ, decide_eq_true h⟩)

/-- Step 4 theorem (general): every countermodel certifying `a` falsifies `a` itself. -/
theorem countermodel_falsifies_assumption {Γ : List Formula} {a φ : Formula}
    {v : Valuation} (hd : Derivation Γ φ) (hv : Satisfies v (without Γ a))
    (hφ : eval v φ = false) : eval v a = false := by
  cases ha : eval v a with
  | false => rfl
  | true =>
    have := derivation_sound hd v (satisfies_of_without hv ha)
    rw [hφ] at this
    exact absurd this (by decide)

/-- Weakening: adding premises never removes conclusions. -/
theorem weakening {Γ : List Formula} {φ : Formula} (h : Derivation Γ φ) :
    ∀ {Δ : List Formula}, (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → Derivation Δ φ := by
  induction h with
  | assumption hmem => intro Δ hsub; exact .assumption (hsub _ hmem)
  | truth => intro Δ _; exact .truth
  | andIntro _ _ ih₁ ih₂ => intro Δ hsub; exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andLeft _ ih => intro Δ hsub; exact .andLeft (ih hsub)
  | andRight _ ih => intro Δ hsub; exact .andRight (ih hsub)
  | impIntro _ ih =>
    intro Δ hsub
    exact .impIntro (ih (fun ψ hψ => by
      rw [List.mem_cons] at hψ ⊢
      exact hψ.imp id (hsub ψ)))
  | modusPonens _ _ ih₁ ih₂ => intro Δ hsub; exact .modusPonens (ih₁ hsub) (ih₂ hsub)

/-- Deduction theorem (general): making a hidden premise explicit as an
    antecedent preserves derivability exactly. -/
theorem surface_iff {Γ : List Formula} {a φ : Formula} :
    Derivation (a :: Γ) φ ↔ Derivation Γ (.imp a φ) := by
  constructor
  · exact .impIntro
  · intro h
    exact .modusPonens (weakening h (fun ψ hψ => by simp [hψ])) (.assumption (by simp))

/-- Concrete worked example (limit): surfacing is not testing — `a → b` holds
    even when both `a` and `b` are false. -/
theorem surfacing_is_not_testing :
    ∃ v : Valuation, eval v (.imp (.atom 0) (.atom 1)) = true ∧
      eval v (.atom 0) = false ∧ eval v (.atom 1) = false :=
  ⟨fun _ => false, by decide⟩

/-- Concrete worked example: in `[a, a → b] ⊢ b`, `a` is load-bearing. -/
theorem example_loadBearing :
    LoadBearing [.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0) (.atom 1) := by
  have hw : without [Formula.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0)
      = [.imp (.atom 0) (.atom 1)] := by decide
  apply loadBearing_of_countermodel (v := fun _ => false)
  · exact .modusPonens (p := .atom 0) (.assumption (by simp)) (.assumption (by simp))
  · rw [hw]
    intro ψ hψ
    rw [List.mem_singleton] at hψ
    subst hψ
    rfl
  · rfl

/-- Needed-hypothesis witness (Point 5): without a countermodel for the reduced
    plan, a cosmetic assumption `a` in `[a, b] ⊢ b` is derivable yet NOT
    load-bearing. -/
theorem cosmetic_assumption_not_loadBearing :
    Derivation [.atom 0, .atom 1] (.atom 1) ∧
      ¬ LoadBearing [.atom 0, .atom 1] (.atom 0) (.atom 1) := by
  refine ⟨.assumption (by simp), ?_⟩
  intro ⟨_, hnot⟩
  have hw : without [Formula.atom 0, .atom 1] (.atom 0) = [.atom 1] := by decide
  rw [hw] at hnot
  exact hnot (.assumption (by simp))

/-- Needed-hypothesis witness (Point 5): without `Derivation Γ φ`, a countermodel
    for `without [a] a` does not certify `LoadBearing [a] a b`. -/
theorem underivable_plan_not_loadBearing :
    (∃ v : Valuation, Satisfies v (without [.atom 0] (.atom 0)) ∧
      eval v (.atom 1) = false) ∧
    ¬ LoadBearing [.atom 0] (.atom 0) (.atom 1) := by
  refine ⟨⟨fun _ => false, ?_, rfl⟩, ?_⟩
  · intro ψ hψ
    have hw : without [Formula.atom 0] (.atom 0) = [] := by decide
    rw [hw] at hψ
    cases hψ
  · intro ⟨hd, _⟩
    have hv : Satisfies (fun n => if n = 0 then true else false) [.atom 0] := by
      intro ψ hψ
      rw [List.mem_singleton] at hψ
      subst hψ
      rfl
    have hbad := derivation_sound hd (fun n => if n = 0 then true else false) hv
    exact absurd hbad (by decide)

/-- `¬¬a`, written out in minimal logic. -/
def nn0 : Formula := .imp (.imp (.atom 0) .falsum) .falsum

/-- Concrete worked example (limit): the Boolean countermodel test is sound
    but incomplete in minimal logic — `a` is load-bearing in `[a, ¬¬a] ⊢ a`,
    yet no Boolean countermodel exists for `[¬¬a]`. -/
theorem boolean_test_incomplete :
    LoadBearing [.atom 0, nn0] (.atom 0) (.atom 0) ∧
      ∀ v : Valuation, Satisfies v (without [.atom 0, nn0] (.atom 0)) →
        eval v (.atom 0) = true := by
  have hw : without [Formula.atom 0, nn0] (.atom 0) = [nn0] := by decide
  refine ⟨⟨.assumption (by simp), ?_⟩, ?_⟩
  · rw [hw]
    intro h
    exact HummblFormalization.Logic.Minimal.dne_not_derivable (surface_iff.mp h)
  · intro v hv
    rw [hw] at hv
    have := hv nn0 (by simp)
    cases h0 : v 0
    · simp [nn0, eval, h0] at this
    · simp [eval, h0]

/-- Concrete worked example (Point 6 simplification witness): removing one
    premise at a time misses jointly necessary premises — in `[a, a ∧ a] ⊢ a`,
    neither premise is individually `LoadBearing`, yet `a` is not derivable
    from `[]`. -/
theorem joint_premises_missed_by_single_removal :
    Derivation [.atom 0, .and (.atom 0) (.atom 0)] (.atom 0) ∧
      ¬ LoadBearing [.atom 0, .and (.atom 0) (.atom 0)] (.atom 0) (.atom 0) ∧
      ¬ LoadBearing [.atom 0, .and (.atom 0) (.atom 0)] (.and (.atom 0) (.atom 0)) (.atom 0) ∧
      ¬ Derivation [] (.atom 0) := by
  refine ⟨.assumption (by simp), ?_, ?_, ?_⟩
  · intro ⟨_, hnot⟩
    have hw : without [Formula.atom 0, .and (.atom 0) (.atom 0)] (.atom 0) =
        [.and (.atom 0) (.atom 0)] := by decide
    rw [hw] at hnot
    exact hnot (.andLeft (q := .atom 0) (.assumption (by simp)))
  · intro ⟨_, hnot⟩
    have hw : without [Formula.atom 0, .and (.atom 0) (.atom 0)] (.and (.atom 0) (.atom 0)) =
        [.atom 0] := by decide
    rw [hw] at hnot
    exact hnot (.assumption (by simp))
  · exact not_derivable_of_countermodel (v := fun _ => false) (by intro ψ h; cases h) rfl

end HummblFormalization.Base120.Semantics.P15
