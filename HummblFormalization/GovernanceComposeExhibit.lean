import Init

/-!
# Governance compose exhibit — compositional safety invariants, non-interference, shields, and refinement

Meta-level capstone formalization exhibit for HUMMBL composable governance
(`MISSION.md`: "governance *when stated as theorems*"). Models a generic
deterministic guarded transition system (`GuardSystem S E`) and proves that
inductive safety invariants compose cleanly across four architectural patterns:
conjunctive invariant strengthening, interleaved parallel products with exact
non-interference, synchronous lockstep products, fail-closed boolean safety
shields, and simulation homomorphisms.

## Main results

1. **Universal trace safety & conjunctive strengthening**: every `GuardSystem`
   preserves its invariant across arbitrary finite event traces
   (`guardSystem_trace_preserved`), respects trace concatenation
   (`runSys_append`), and strengthens compositionally with any second inductive
   invariant (`conjunction_trace_preserved`).
2. **Interleaved parallel composition & exact non-interference**: composing two
   independent guarded systems `G₁` and `G₂` under interleaved `Sum E₁ E₂`
   events (`interleaveStep`) preserves `G₁.inv s₁ ∧ G₂.inv s₂` across every
   trace (`interleave_trace_preserved`), and the projected state of each
   subsystem equals running only its own filtered event stream
   (`interleave_proj_left`, `interleave_proj_right`).
3. **Synchronous lockstep composition**: composing `G₁` and `G₂` over shared
   events `E` (`syncStep`) decomposes componentwise across traces
   (`sync_run_eq`) and preserves `G₁.inv s₁ ∧ G₂.inv s₂`
   (`sync_trace_preserved`).
4. **Universal fail-closed runtime safety shield**: wrapping any arbitrary
   transition function `rawStep` with a boolean invariant check `safe : S → Bool`
   (`shieldStep`) always preserves `safe s = true` across every trace
   (`shield_trace_preserved`) while remaining completely transparent, starting
   from a safe state (`safe s = true`), whenever `rawStep` already respects
   `safe` (`shield_transparent_when_safe`).
5. **Simulation refinement & invariant pullback**: any state homomorphism
   `h : S₁ → S₂` commuting with single steps commutes with arbitrary traces
   (`sim_trace_commutes`) and pulls back every abstract invariant from `G₂` to
   a concrete trace invariant on `G₁` (`sim_pulls_back_trace_inv`).

## What this is NOT

* Not a concurrent thread-scheduler or asynchronous message-passing runtime.
* Not a claim about liveness/fairness properties (strictly safety invariants
  and deterministic trace homomorphisms).
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.GovernanceComposeExhibit

-------------------------------------------------------------------------------
-- 1. Guarded transition systems & universal trace safety
-------------------------------------------------------------------------------

/-- Execute a finite event trace sequentially under transition function `step`. -/
def runSys {S E : Type} (step : S → E → S) : List E → S → S
  | [], s => s
  | e :: rest, s => runSys step rest (step s e)

/-- A deterministic state machine bundled with an inductive safety invariant. -/
structure GuardSystem (S E : Type) where
  step : S → E → S
  inv : S → Prop
  preserved : ∀ s e, inv s → inv (step s e)

theorem runSys_append {S E : Type} (step : S → E → S) (es₁ es₂ : List E) (s : S) :
    runSys step (es₁ ++ es₂) s = runSys step es₂ (runSys step es₁ s) := by
  induction es₁ generalizing s with
  | nil => rfl
  | cons e rest ih => exact ih (step s e)

/-- Universal trace safety: every `GuardSystem` preserves its invariant across
    every finite event trace. -/
theorem guardSystem_trace_preserved {S E : Type} (G : GuardSystem S E)
    (es : List E) (s : S) (hinv : G.inv s) :
    G.inv (runSys G.step es s) := by
  induction es generalizing s with
  | nil => exact hinv
  | cons e rest ih => exact ih (G.step s e) (G.preserved s e hinv)

/-- Conjunctive invariant strengthening: combining `G` with a second inductive
    invariant `inv₂` yields a `GuardSystem` preserving `G.inv s ∧ inv₂ s`. -/
def strengthenSystem {S E : Type} (G : GuardSystem S E) (inv₂ : S → Prop)
    (hpres₂ : ∀ s e, inv₂ s → inv₂ (G.step s e)) : GuardSystem S E where
  step := G.step
  inv := fun s => G.inv s ∧ inv₂ s
  preserved := fun s e h => ⟨G.preserved s e h.1, hpres₂ s e h.2⟩

theorem conjunction_trace_preserved {S E : Type} (G : GuardSystem S E) (inv₂ : S → Prop)
    (hpres₂ : ∀ s e, inv₂ s → inv₂ (G.step s e))
    (es : List E) (s : S) (h1 : G.inv s) (h2 : inv₂ s) :
    G.inv (runSys G.step es s) ∧ inv₂ (runSys G.step es s) :=
  guardSystem_trace_preserved (strengthenSystem G inv₂ hpres₂) es s ⟨h1, h2⟩

-------------------------------------------------------------------------------
-- 2. Interleaved parallel composition & exact non-interference
-------------------------------------------------------------------------------

/-- Interleaved product transition routing `Sum.inl` to subsystem 1 and `Sum.inr` to subsystem 2. -/
def interleaveStep {S₁ S₂ E₁ E₂ : Type}
    (step₁ : S₁ → E₁ → S₁) (step₂ : S₂ → E₂ → S₂) :
    (S₁ × S₂) → Sum E₁ E₂ → (S₁ × S₂)
  | (s₁, s₂), Sum.inl e₁ => (step₁ s₁ e₁, s₂)
  | (s₁, s₂), Sum.inr e₂ => (s₁, step₂ s₂ e₂)

/-- Filter only left-subsystem events from an interleaved event stream. -/
def filterLeft {E₁ E₂ : Type} : List (Sum E₁ E₂) → List E₁
  | [] => []
  | Sum.inl e₁ :: rest => e₁ :: filterLeft rest
  | Sum.inr _ :: rest => filterLeft rest

/-- Filter only right-subsystem events from an interleaved event stream. -/
def filterRight {E₁ E₂ : Type} : List (Sum E₁ E₂) → List E₂
  | [] => []
  | Sum.inl _ :: rest => filterRight rest
  | Sum.inr e₂ :: rest => e₂ :: filterRight rest

/-- Parallel interleaved product of two independent guarded systems. -/
def interleaveSystem {S₁ S₂ E₁ E₂ : Type}
    (G₁ : GuardSystem S₁ E₁) (G₂ : GuardSystem S₂ E₂) :
    GuardSystem (S₁ × S₂) (Sum E₁ E₂) where
  step := interleaveStep G₁.step G₂.step
  inv := fun p => G₁.inv p.1 ∧ G₂.inv p.2
  preserved := fun p ev h => by
    cases p with
    | mk s₁ s₂ =>
      cases ev with
      | inl e₁ => exact ⟨G₁.preserved s₁ e₁ h.1, h.2⟩
      | inr e₂ => exact ⟨h.1, G₂.preserved s₂ e₂ h.2⟩

theorem interleave_trace_preserved {S₁ S₂ E₁ E₂ : Type}
    (G₁ : GuardSystem S₁ E₁) (G₂ : GuardSystem S₂ E₂)
    (es : List (Sum E₁ E₂)) (s₁ : S₁) (s₂ : S₂)
    (h1 : G₁.inv s₁) (h2 : G₂.inv s₂) :
    G₁.inv (runSys (interleaveStep G₁.step G₂.step) es (s₁, s₂)).1 ∧
      G₂.inv (runSys (interleaveStep G₁.step G₂.step) es (s₁, s₂)).2 :=
  guardSystem_trace_preserved (interleaveSystem G₁ G₂) es (s₁, s₂) ⟨h1, h2⟩

/-- Exact non-interference (left projection): subsystem 1's final state depends
    solely on `filterLeft es` and is completely unaffected by subsystem 2 events. -/
theorem interleave_proj_left {S₁ S₂ E₁ E₂ : Type}
    (step₁ : S₁ → E₁ → S₁) (step₂ : S₂ → E₂ → S₂)
    (es : List (Sum E₁ E₂)) (s₁ : S₁) (s₂ : S₂) :
    (runSys (interleaveStep step₁ step₂) es (s₁, s₂)).1 =
    runSys step₁ (filterLeft es) s₁ := by
  induction es generalizing s₁ s₂ with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | inl e₁ => exact ih (step₁ s₁ e₁) s₂
    | inr e₂ => exact ih s₁ (step₂ s₂ e₂)

/-- Exact non-interference (right projection): subsystem 2's final state depends
    solely on `filterRight es` and is completely unaffected by subsystem 1 events. -/
theorem interleave_proj_right {S₁ S₂ E₁ E₂ : Type}
    (step₁ : S₁ → E₁ → S₁) (step₂ : S₂ → E₂ → S₂)
    (es : List (Sum E₁ E₂)) (s₁ : S₁) (s₂ : S₂) :
    (runSys (interleaveStep step₁ step₂) es (s₁, s₂)).2 =
    runSys step₂ (filterRight es) s₂ := by
  induction es generalizing s₁ s₂ with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | inl e₁ => exact ih (step₁ s₁ e₁) s₂
    | inr e₂ => exact ih s₁ (step₂ s₂ e₂)

-------------------------------------------------------------------------------
-- 3. Synchronous lockstep composition
-------------------------------------------------------------------------------

/-- Synchronous lockstep transition advancing both subsystems on each shared event `e`. -/
def syncStep {S₁ S₂ E : Type} (step₁ : S₁ → E → S₁) (step₂ : S₂ → E → S₂) :
    (S₁ × S₂) → E → (S₁ × S₂)
  | (s₁, s₂), e => (step₁ s₁ e, step₂ s₂ e)

/-- Synchronous lockstep product of two guarded systems over a shared event alphabet. -/
def syncSystem {S₁ S₂ E : Type} (G₁ : GuardSystem S₁ E) (G₂ : GuardSystem S₂ E) :
    GuardSystem (S₁ × S₂) E where
  step := syncStep G₁.step G₂.step
  inv := fun p => G₁.inv p.1 ∧ G₂.inv p.2
  preserved := fun p e h => by
    cases p with
    | mk s₁ s₂ => exact ⟨G₁.preserved s₁ e h.1, G₂.preserved s₂ e h.2⟩

theorem sync_run_eq {S₁ S₂ E : Type} (step₁ : S₁ → E → S₁) (step₂ : S₂ → E → S₂)
    (es : List E) (s₁ : S₁) (s₂ : S₂) :
    runSys (syncStep step₁ step₂) es (s₁, s₂) =
    (runSys step₁ es s₁, runSys step₂ es s₂) := by
  induction es generalizing s₁ s₂ with
  | nil => rfl
  | cons e rest ih => exact ih (step₁ s₁ e) (step₂ s₂ e)

theorem sync_trace_preserved {S₁ S₂ E : Type} (G₁ : GuardSystem S₁ E) (G₂ : GuardSystem S₂ E)
    (es : List E) (s₁ : S₁) (s₂ : S₂) (h1 : G₁.inv s₁) (h2 : G₂.inv s₂) :
    G₁.inv (runSys (syncStep G₁.step G₂.step) es (s₁, s₂)).1 ∧
      G₂.inv (runSys (syncStep G₁.step G₂.step) es (s₁, s₂)).2 :=
  guardSystem_trace_preserved (syncSystem G₁ G₂) es (s₁, s₂) ⟨h1, h2⟩

-------------------------------------------------------------------------------
-- 4. Universal fail-closed runtime safety shield
-------------------------------------------------------------------------------

/-- Fail-closed runtime shield: commits `rawStep s e` iff `safe` accepts the
    successor state; otherwise rejects the transition and stays at `s`. -/
def shieldStep {S E : Type} (rawStep : S → E → S) (safe : S → Bool) (s : S) (e : E) : S :=
  match safe (rawStep s e) with
  | true => rawStep s e
  | false => s

/-- Any arbitrary transition function wrapped by `shieldStep` forms a `GuardSystem`
    whose inductive invariant is `safe s = true`. -/
def shieldSystem {S E : Type} (rawStep : S → E → S) (safe : S → Bool) :
    GuardSystem S E where
  step := shieldStep rawStep safe
  inv := fun s => safe s = true
  preserved := fun s e hs => by
    unfold shieldStep
    cases h : safe (rawStep s e) with
    | true => exact h
    | false => exact hs

theorem shield_trace_preserved {S E : Type} (rawStep : S → E → S) (safe : S → Bool)
    (es : List E) (s : S) (hs : safe s = true) :
    safe (runSys (shieldStep rawStep safe) es s) = true :=
  guardSystem_trace_preserved (shieldSystem rawStep safe) es s hs

/-- Transparency: starting from a safe state (`safe s = true`), when `rawStep`
    already preserves `safe`, the runtime shield behaves identically to `rawStep`
    on every finite trace. -/
theorem shield_transparent_when_safe {S E : Type} (rawStep : S → E → S) (safe : S → Bool)
    (hraw : ∀ s e, safe s = true → safe (rawStep s e) = true)
    (es : List E) (s : S) (hs : safe s = true) :
    runSys (shieldStep rawStep safe) es s = runSys rawStep es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have hnext : safe (rawStep s e) = true := hraw s e hs
    have hstep : shieldStep rawStep safe s e = rawStep s e := by
      unfold shieldStep
      rw [hnext]
    change runSys (shieldStep rawStep safe) rest (shieldStep rawStep safe s e) =
      runSys rawStep rest (rawStep s e)
    rw [hstep]
    exact ih (rawStep s e) hnext

-------------------------------------------------------------------------------
-- 5. Simulation homomorphisms & invariant pullback
-------------------------------------------------------------------------------

/-- A state homomorphism commuting with single-step transitions commutes with
    every finite event trace. -/
theorem sim_trace_commutes {S₁ S₂ E : Type}
    (step₁ : S₁ → E → S₁) (step₂ : S₂ → E → S₂) (h : S₁ → S₂)
    (hcomm : ∀ s e, h (step₁ s e) = step₂ (h s) e)
    (es : List E) (s : S₁) :
    h (runSys step₁ es s) = runSys step₂ es (h s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change h (runSys step₁ rest (step₁ s e)) = runSys step₂ rest (step₂ (h s) e)
    rw [ih (step₁ s e), hcomm s e]

/-- Invariant pullback: if `h` simulates concrete `step₁` inside abstract
    `GuardSystem` `G₂`, then `fun s => G₂.inv (h s)` is preserved across every
    concrete trace. -/
theorem sim_pulls_back_trace_inv {S₁ S₂ E : Type}
    (step₁ : S₁ → E → S₁) (G₂ : GuardSystem S₂ E) (h : S₁ → S₂)
    (hcomm : ∀ s e, h (step₁ s e) = G₂.step (h s) e)
    (es : List E) (s : S₁) (hinit : G₂.inv (h s)) :
    G₂.inv (h (runSys step₁ es s)) := by
  rw [sim_trace_commutes step₁ G₂.step h hcomm es s]
  exact guardSystem_trace_preserved G₂ es (h s) hinit

end HummblFormalization.GovernanceComposeExhibit
