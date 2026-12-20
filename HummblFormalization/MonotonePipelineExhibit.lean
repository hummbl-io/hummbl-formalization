import Init

/-!
# Monotone pipeline exhibit — fail-closed stage gating, short-circuit composition, and first-failure localization

Formalization exhibit for HUMMBL fail-closed verification pipelines (e.g.,
`lint → build → axiom_check → multi_kernel → admit`; `MISSION.md`: "governance
*when stated as theorems*"). Models a finite pipeline `Pipeline α := List
(α → Bool)` evaluated sequentially with deterministic short-circuiting
(`runPipeline`) that either succeeds (`passed`) or reports the exact 0-based
stage index (`failedAt k`) of the first failing gate.

## Main results

1. **Completeness & fail-closed soundness**: `runPipeline gates x = passed` holds
   if and only if every gate in `gates` accepts `x` (`passed_iff_all_gates_pass`);
   any single failing gate anywhere in the pipeline blocks passage
   (`any_failing_gate_blocks`).
2. **Compositional pipeline algebra**: concatenating two pipelines `p₁ ++ p₂`
   passes iff both `p₁` and `p₂` pass (`pipeline_append_passed_iff`); if `p₁`
   fails at stage `k`, `p₁ ++ p₂` short-circuits with the identical verdict
   `failedAt k` (`pipeline_append_short_circuit`); if `p₁` passes and `p₂` fails
   at stage `k`, `p₁ ++ p₂` fails at stage `p₁.length + k`
   (`pipeline_append_shift_failure`).
3. **Monotone hardening**: adding gates by prepending (`prepend_gate_monotone_fail`)
   or concatenation (`append_pipeline_monotone_fail_left`,
   `append_pipeline_monotone_fail_right`) can never turn a failing pipeline into
   a passing one, and passage transfers pointwise between artifacts: if every gate
   accepting `x` also accepts `y`, a pipeline passing on `x` passes on `y`
   (`pipeline_pointwise_mono`).
4. **Exact first-failure localization**: whenever `runPipeline gates x = failedAt k`,
   `k` is strictly within bounds (`failedAt_lt_length`), gate `k` exists and
   returns `false` (`failedAt_gate_fails`), and every strictly earlier gate
   `j < k` returns `true` (`failedAt_earlier_gates_pass`), bundled together in
   `failedAt_sound_and_first`.

## What this is NOT

* Not a GitHub Actions runner, concurrent DAG scheduler, or impure side-effecting
  build pipeline.
* Not a claim that any YAML workflow file is parsed or executed by Lean.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.MonotonePipelineExhibit

-------------------------------------------------------------------------------
-- 1. Pipeline model & indexed gate lookup
-------------------------------------------------------------------------------

/-- A single boolean verification gate over artifact type `α`. -/
abbrev Gate (α : Type) := α → Bool

/-- Ordered finite sequence of verification gates. -/
abbrev Pipeline (α : Type) := List (Gate α)

/-- Verdict of evaluating a fail-closed stage-gated pipeline. -/
inductive PipelineOutcome where
  | passed
  | failedAt (stageIdx : Nat)

/-- Indexed lookup of the `idx`-th gate in a pipeline (0-based). -/
def gateAt {α : Type} : Pipeline α → Nat → Option (Gate α)
  | [], _ => none
  | g :: _, 0 => some g
  | _ :: rest, idx + 1 => gateAt rest idx

/-- Helper evaluating `gates` starting at 0-based stage offset `offset`. -/
def runPipelineAux {α : Type} (offset : Nat) : Pipeline α → α → PipelineOutcome
  | [], _ => PipelineOutcome.passed
  | g :: rest, x =>
    match g x with
    | true => runPipelineAux (offset + 1) rest x
    | false => PipelineOutcome.failedAt offset

/-- Evaluate a fail-closed pipeline from stage 0 with short-circuit localization. -/
def runPipeline {α : Type} (gates : Pipeline α) (x : α) : PipelineOutcome :=
  runPipelineAux 0 gates x

private theorem runPipelineAux_shift {α : Type} (off₁ off₂ : Nat) (gates : Pipeline α) (x : α) :
    match runPipelineAux off₁ gates x with
    | PipelineOutcome.passed => runPipelineAux off₂ gates x = PipelineOutcome.passed
    | PipelineOutcome.failedAt k =>
      ∃ d, k = off₁ + d ∧ runPipelineAux off₂ gates x = PipelineOutcome.failedAt (off₂ + d) := by
  induction gates generalizing off₁ off₂ with
  | nil => rfl
  | cons g rest ih =>
    dsimp only [runPipelineAux]
    cases hg : g x with
    | false =>
      exact ⟨0, (Nat.add_zero off₁).symm, by rw [Nat.add_zero off₂]⟩
    | true =>
      have hrec := ih (off₁ + 1) (off₂ + 1)
      cases hout : runPipelineAux (off₁ + 1) rest x with
      | passed =>
        rw [hout] at hrec
        exact hrec
      | failedAt k =>
        rw [hout] at hrec
        cases hrec with
        | intro d hd =>
          refine ⟨d + 1, ?_, ?_⟩
          · rw [hd.1, Nat.add_assoc, Nat.add_comm 1 d]
          · rw [hd.2, Nat.add_assoc, Nat.add_comm 1 d]

private theorem runPipelineAux_passed_iff {α : Type} (offset : Nat) (gates : Pipeline α) (x : α) :
    runPipelineAux offset gates x = PipelineOutcome.passed ↔ ∀ g, g ∈ gates → g x = true := by
  induction gates generalizing offset with
  | nil =>
    constructor
    · intro _ _ h
      cases h
    · intro _
      rfl
  | cons g rest ih =>
    dsimp only [runPipelineAux]
    cases hg : g x with
    | false =>
      constructor
      · intro h
        exact PipelineOutcome.noConfusion h
      · intro hall
        have ht : g x = true := hall g (List.Mem.head rest)
        rw [hg] at ht
        exact Bool.noConfusion ht
    | true =>
      constructor
      · intro hpass g' hmem
        cases hmem with
        | head => exact hg
        | tail _ htl => exact (ih (offset + 1)).mp hpass g' htl
      · intro hall
        exact (ih (offset + 1)).mpr (fun g' hmem => hall g' (List.Mem.tail g hmem))

private theorem runPipelineAux_append_passed {α : Type} (offset : Nat)
    (p₁ p₂ : Pipeline α) (x : α)
    (hpass : runPipelineAux offset p₁ x = PipelineOutcome.passed) :
    runPipelineAux offset (p₁ ++ p₂) x = runPipelineAux (offset + p₁.length) p₂ x := by
  induction p₁ generalizing offset with
  | nil =>
    change runPipelineAux offset p₂ x = runPipelineAux (offset + 0) p₂ x
    rw [Nat.add_zero]
  | cons g rest ih =>
    dsimp only [runPipelineAux] at hpass
    change runPipelineAux offset (g :: (rest ++ p₂)) x =
      runPipelineAux (offset + (rest.length + 1)) p₂ x
    dsimp only [runPipelineAux]
    cases hg : g x with
    | false =>
      rw [hg] at hpass
      exact PipelineOutcome.noConfusion hpass
    | true =>
      rw [hg] at hpass
      rw [ih (offset + 1) hpass]
      have hlen : offset + 1 + rest.length = offset + (rest.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      rw [hlen]

private theorem runPipelineAux_append_failed {α : Type} (offset k : Nat)
    (p₁ p₂ : Pipeline α) (x : α)
    (hfail : runPipelineAux offset p₁ x = PipelineOutcome.failedAt k) :
    runPipelineAux offset (p₁ ++ p₂) x = PipelineOutcome.failedAt k := by
  induction p₁ generalizing offset with
  | nil => exact PipelineOutcome.noConfusion hfail
  | cons g rest ih =>
    dsimp only [runPipelineAux] at hfail
    change runPipelineAux offset (g :: (rest ++ p₂)) x = PipelineOutcome.failedAt k
    dsimp only [runPipelineAux]
    cases hg : g x with
    | false =>
      rw [hg] at hfail
      exact hfail
    | true =>
      rw [hg] at hfail
      exact ih (offset + 1) hfail

-------------------------------------------------------------------------------
-- 2. Completeness, composition, and monotone hardening theorems
-------------------------------------------------------------------------------

theorem empty_pipeline_passes {α : Type} (x : α) :
    runPipeline ([] : Pipeline α) x = PipelineOutcome.passed :=
  rfl

theorem single_gate_pass_iff {α : Type} (g : Gate α) (x : α) :
    runPipeline [g] x = PipelineOutcome.passed ↔ g x = true := by
  unfold runPipeline runPipelineAux
  cases g x with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false => exact ⟨fun h => PipelineOutcome.noConfusion h, fun h => Bool.noConfusion h⟩

theorem single_gate_fail_at_zero {α : Type} (g : Gate α) (x : α) (hf : g x = false) :
    runPipeline [g] x = PipelineOutcome.failedAt 0 := by
  unfold runPipeline runPipelineAux
  rw [hf]

/-- Exact completeness & soundness: a pipeline passes iff every gate passes. -/
theorem passed_iff_all_gates_pass {α : Type} (gates : Pipeline α) (x : α) :
    runPipeline gates x = PipelineOutcome.passed ↔ ∀ g, g ∈ gates → g x = true :=
  runPipelineAux_passed_iff 0 gates x

/-- Fail-closed safety: any single failing gate anywhere in the pipeline blocks passage. -/
theorem any_failing_gate_blocks {α : Type} (gates : Pipeline α) (x : α) (g : Gate α)
    (hmem : g ∈ gates) (hfail : g x = false) :
    runPipeline gates x ≠ PipelineOutcome.passed := fun hpass => by
  have ht : g x = true := (passed_iff_all_gates_pass gates x).mp hpass g hmem
  rw [hfail] at ht
  exact Bool.noConfusion ht

/-- Compositional passage: `p₁ ++ p₂` passes iff both `p₁` and `p₂` pass. -/
theorem pipeline_append_passed_iff {α : Type} (p₁ p₂ : Pipeline α) (x : α) :
    runPipeline (p₁ ++ p₂) x = PipelineOutcome.passed ↔
    runPipeline p₁ x = PipelineOutcome.passed ∧ runPipeline p₂ x = PipelineOutcome.passed := by
  unfold runPipeline
  cases h1 : runPipelineAux 0 p₁ x with
  | failedAt k =>
    have hf : runPipelineAux 0 (p₁ ++ p₂) x = PipelineOutcome.failedAt k :=
      runPipelineAux_append_failed 0 k p₁ p₂ x h1
    rw [hf]
    exact ⟨fun h => PipelineOutcome.noConfusion h, fun h => PipelineOutcome.noConfusion h.1⟩
  | passed =>
    rw [runPipelineAux_append_passed 0 p₁ p₂ x h1, Nat.zero_add]
    have hsh := runPipelineAux_shift p₁.length 0 p₂ x
    have hsh2 := runPipelineAux_shift 0 p₁.length p₂ x
    constructor
    · intro hp
      rw [hp] at hsh
      exact ⟨rfl, hsh⟩
    · intro pair
      rw [pair.2] at hsh2
      exact hsh2

/-- Short-circuit preservation: if `p₁` fails at `k`, `p₁ ++ p₂` fails at `k`. -/
theorem pipeline_append_short_circuit {α : Type} (p₁ p₂ : Pipeline α) (x : α) (k : Nat)
    (hfail : runPipeline p₁ x = PipelineOutcome.failedAt k) :
    runPipeline (p₁ ++ p₂) x = PipelineOutcome.failedAt k :=
  runPipelineAux_append_failed 0 k p₁ p₂ x hfail

/-- Exact failure-index shift: if `p₁` passes and `p₂` fails at `k`, then
    `p₁ ++ p₂` fails at `p₁.length + k`. -/
theorem pipeline_append_shift_failure {α : Type} (p₁ p₂ : Pipeline α) (x : α) (k : Nat)
    (hpass : runPipeline p₁ x = PipelineOutcome.passed)
    (hfail : runPipeline p₂ x = PipelineOutcome.failedAt k) :
    runPipeline (p₁ ++ p₂) x = PipelineOutcome.failedAt (p₁.length + k) := by
  unfold runPipeline
  rw [runPipelineAux_append_passed 0 p₁ p₂ x hpass, Nat.zero_add]
  have hsh := runPipelineAux_shift 0 p₁.length p₂ x
  unfold runPipeline at hfail
  rw [hfail] at hsh
  cases hsh with
  | intro d hd =>
    have hkeq : k = d := by
      have h0 : 0 + d = d := Nat.zero_add d
      exact Eq.trans hd.1 h0
    rw [hkeq]
    exact hd.2

theorem prepend_gate_monotone_fail {α : Type} (g : Gate α) (gates : Pipeline α) (x : α)
    (hfail : runPipeline gates x ≠ PipelineOutcome.passed) :
    runPipeline (g :: gates) x ≠ PipelineOutcome.passed := fun hpass => by
  have hall := (passed_iff_all_gates_pass (g :: gates) x).mp hpass
  exact hfail ((passed_iff_all_gates_pass gates x).mpr (fun g' hm => hall g' (List.Mem.tail g hm)))

theorem append_pipeline_monotone_fail_left {α : Type} (p₁ p₂ : Pipeline α) (x : α)
    (hfail : runPipeline p₁ x ≠ PipelineOutcome.passed) :
    runPipeline (p₁ ++ p₂) x ≠ PipelineOutcome.passed := fun hpass =>
  hfail ((pipeline_append_passed_iff p₁ p₂ x).mp hpass).1

theorem append_pipeline_monotone_fail_right {α : Type} (p₁ p₂ : Pipeline α) (x : α)
    (hfail : runPipeline p₂ x ≠ PipelineOutcome.passed) :
    runPipeline (p₁ ++ p₂) x ≠ PipelineOutcome.passed := fun hpass =>
  hfail ((pipeline_append_passed_iff p₁ p₂ x).mp hpass).2

theorem pipeline_pointwise_mono {α : Type} (gates : Pipeline α) (x y : α)
    (hmono : ∀ g, g ∈ gates → g x = true → g y = true)
    (hpass : runPipeline gates x = PipelineOutcome.passed) :
    runPipeline gates y = PipelineOutcome.passed :=
  (passed_iff_all_gates_pass gates y).mpr
    (fun g hm => hmono g hm ((passed_iff_all_gates_pass gates x).mp hpass g hm))

-------------------------------------------------------------------------------
-- 3. Exact first-failure localization
-------------------------------------------------------------------------------

private theorem runPipelineAux_failed_localize {α : Type} (offset : Nat)
    (gates : Pipeline α) (x : α) (k : Nat)
    (hfail : runPipelineAux offset gates x = PipelineOutcome.failedAt k) :
    ∃ d, k = offset + d ∧ d < gates.length ∧
      (∃ g, gateAt gates d = some g ∧ g x = false) ∧
      (∀ j, j < d → ∀ g, gateAt gates j = some g → g x = true) := by
  induction gates generalizing offset with
  | nil => exact PipelineOutcome.noConfusion hfail
  | cons g rest ih =>
    dsimp only [runPipelineAux] at hfail
    cases hg : g x with
    | false =>
      rw [hg] at hfail
      have hk : offset = k := PipelineOutcome.failedAt.inj hfail
      refine ⟨0, Eq.trans hk.symm (Nat.add_zero offset).symm, Nat.zero_lt_succ rest.length,
        ⟨g, rfl, hg⟩, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | true =>
      rw [hg] at hfail
      cases ih (offset + 1) hfail with
      | intro d' hd' =>
        refine ⟨d' + 1, ?_, Nat.succ_lt_succ hd'.2.1, hd'.2.2.1, ?_⟩
        · rw [hd'.1, Nat.add_assoc, Nat.add_comm 1 d']
        · intro j hj g' hgat
          cases j with
          | zero =>
            have hgeq : g = g' := Option.some.inj hgat
            rw [← hgeq]
            exact hg
          | succ j' =>
            exact hd'.2.2.2 j' (Nat.lt_of_succ_lt_succ hj) g' hgat

/-- Exact first-failure localization: `runPipeline gates x = failedAt k` implies
    `k < gates.length`, gate `k` fails, and every earlier gate `j < k` passed. -/
theorem failedAt_sound_and_first {α : Type} (gates : Pipeline α) (x : α) (k : Nat)
    (hfail : runPipeline gates x = PipelineOutcome.failedAt k) :
    k < gates.length ∧
      (∃ g, gateAt gates k = some g ∧ g x = false) ∧
      (∀ j, j < k → ∀ g, gateAt gates j = some g → g x = true) := by
  cases runPipelineAux_failed_localize 0 gates x k hfail with
  | intro d hd =>
    have hkeq : k = d := Eq.trans hd.1 (Nat.zero_add d)
    rw [hkeq]
    exact hd.2

theorem failedAt_lt_length {α : Type} (gates : Pipeline α) (x : α) (k : Nat)
    (hfail : runPipeline gates x = PipelineOutcome.failedAt k) :
    k < gates.length :=
  (failedAt_sound_and_first gates x k hfail).1

theorem failedAt_gate_fails {α : Type} (gates : Pipeline α) (x : α) (k : Nat)
    (hfail : runPipeline gates x = PipelineOutcome.failedAt k) :
    ∃ g, gateAt gates k = some g ∧ g x = false :=
  (failedAt_sound_and_first gates x k hfail).2.1

theorem failedAt_earlier_gates_pass {α : Type} (gates : Pipeline α) (x : α) (k : Nat)
    (hfail : runPipeline gates x = PipelineOutcome.failedAt k)
    (j : Nat) (hj : j < k) (g : Gate α) (hg : gateAt gates j = some g) :
    g x = true :=
  (failedAt_sound_and_first gates x k hfail).2.2 j hj g hg

end HummblFormalization.MonotonePipelineExhibit
