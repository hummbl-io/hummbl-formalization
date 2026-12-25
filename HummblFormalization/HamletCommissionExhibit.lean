import Init
import HummblFormalization.PerspectiveExhibit
import HummblFormalization.GovernanceComposeExhibit

/-!
# Hamlet commission exhibit — stale observations, forged seals, and issuer-bound execution

Implementation of the owner-approved pilot specification
`docs/architecture/HAMLET_COMMISSION_PILOT_SPEC.md` (v0.4). Encodes the forged
commission plot thread (Act 4.3 / 5.2; evidence ledger in
`research/hamlet-commission/PROVENANCE.md`) to formalize the HUMMBL multi-agent
claim:

> What an agent saw was true when it saw it, but may have changed since. A
> document alone doesn't always show whether its issuer authorized it. Acting
> is safe if the order is checked against the issuer's record in the same step,
> or if an earlier check against that record is tied to the exact document acted
> on. This assumes orders are never revoked.

Reuses `HummblFormalization.PerspectiveExhibit.not_respectsFrame_of_blindspot_split`
(for H4) and `HummblFormalization.GovernanceComposeExhibit.guardSystem_trace_preserved`
(for H3, H5, and H7), per Section 4.4 of the specification.

## Main results (Section 4.1)

* **H1 `asOf_sound`** (General): for every policy and event trace replaying to
  `w`, if `w.seen a = some (d, t)`, then the first `t` events replay to a world
  whose packet was `some d`.
* **H2 `seen_goes_stale`** (Witness, A3): under `openPol`, `play` replays to a
  world where Claudius's observation is `(⟨killHamlet, true⟩, 1)` (true at tick
  1), no longer equals the current packet, and no later event in `play` is by
  Claudius.
* **H3 `exclusive_seal_sound`** (General, A1; via `guardSystem_trace_preserved`):
  for every policy, if no `alter` event in `es` uses a signet (`hasSignet = false`),
  then any sealed packet in the resulting world has its order in `issued`.
* **H4 `no_document_rule`** (Impossibility, A1/A4/A6/E12; via
  `PerspectiveExhibit.not_respectsFrame_of_blindspot_split`): after the first
  three events of `play` and `genuine` under `openPol`, `seen england` is
  identical while `authorized` holds in `genuine` and fails in `play`, so
  `authorized` does not respect England's observation frame.
* **H5 `issuer_checked_safe`** (General, A2/A7; via `guardSystem_trace_preserved`):
  under `sameStep`, every order in `done` is in `issued`.
* **H6 `split_check_unsafe`** (Counterexample): under `split`, approving before
  tampering allows executing an order never in `issued`.
* **H7 `bound_approval_safe`** (General, A2/A7; via `guardSystem_trace_preserved`):
  under `bound`, every order in `done` is in `issued`.
* **Controls C1–C9** (`control_c1` .. `control_c9`, Section 4.2): non-vacuity
  and contrast checks for H1, H3, H4, H5, H6, and H7.

## What this is NOT (Section 1.4)

* Not a proof about Shakespeare's text or intent.
* Not a claim of novelty over prior narrative formalization or stateful agent
  policy enforcement work (see Section 1.4 of the spec).
* Not a claim that any deployed HUMMBL service implements this model, or that
  an issuer check was available in the play.
* Does not cover order revocation (`issued` only grows — Assumption A2) or
  single-execution idempotency.
* `H2` and `H6` are single finite witnesses; `H4` rests on one matched pair
  including the counterfactual trace `genuine` (E12).
* Init-only (no Mathlib, PhysLib, or Foundation). No `sorry`, `axiom`,
  `partial`, `unsafe`, or `native_decide`.
-/

namespace HummblFormalization.HamletCommissionExhibit

open HummblFormalization.PerspectiveExhibit
open HummblFormalization.GovernanceComposeExhibit

-------------------------------------------------------------------------------
-- 1. Model types, empty world, transitions, and replay (Section 3.1–3.2)
-------------------------------------------------------------------------------

inductive Agent where
  | claudius
  | hamlet
  | bearers
  | england
  | horatio
  deriving DecidableEq, Repr

inductive Order where
  | killHamlet
  | killBearers
  deriving DecidableEq, Repr

structure Doc where
  order : Order
  sealed : Bool
  deriving DecidableEq, Repr

structure World where
  issued : List Order
  packet : Option Doc
  done : List Order
  tick : Nat
  seen : Agent → Option (Doc × Nat)
  approved : Agent → Option Doc

/-- Execution policy (`openPol` denotes the spec's `open` policy). -/
inductive Policy where
  | openPol
  | sameStep
  | split
  | bound
  deriving DecidableEq, Repr

inductive Event where
  | issue (o : Order)
  | alter (a : Agent) (o : Order) (hasSignet : Bool)
  | inspect (a : Agent)
  | approve (a : Agent)
  | execute (a : Agent)
  deriving DecidableEq, Repr

def emptyWorld : World where
  issued := []
  packet := none
  done := []
  tick := 0
  seen := fun _ => none
  approved := fun _ => none

def updateAgent {α : Type} (f : Agent → α) (a : Agent) (v : α) : Agent → α :=
  fun x => if x = a then v else f x

def orderMemBool (o : Order) : List Order → Bool
  | [] => false
  | x :: xs => decide (x = o) || orderMemBool o xs

private theorem orderMemBool_true_iff (o : Order) (xs : List Order) :
    orderMemBool o xs = true ↔ o ∈ xs := by
  induction xs with
  | nil =>
    exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | cons x rest ih =>
    unfold orderMemBool
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl heq.symm
      | inr htail => exact Or.inr (ih.mp htail)
    · intro h
      cases h with
      | inl heq => exact Or.inl heq.symm
      | inr htail => exact Or.inr (ih.mpr htail)

def policyAllows (pol : Policy) (w : World) (a : Agent) (d : Doc) : Bool :=
  match pol with
  | .openPol => true
  | .sameStep => orderMemBool d.order w.issued
  | .split => (w.approved a).isSome
  | .bound => decide (w.approved a = some d)

/-- Single-step transition `step pol w e`, returning `none` when an event fails. -/
def step (pol : Policy) (w : World) : Event → Option World
  | .issue o =>
    let d : Doc := ⟨o, true⟩
    let t := w.tick + 1
    some {
      issued := o :: w.issued
      packet := some d
      done := w.done
      tick := t
      seen := updateAgent w.seen .claudius (some (d, t))
      approved := w.approved
    }
  | .alter a o hasSignet =>
    match w.packet with
    | none => none
    | some _ =>
      let d : Doc := ⟨o, hasSignet⟩
      let t := w.tick + 1
      some {
        issued := w.issued
        packet := some d
        done := w.done
        tick := t
        seen := updateAgent w.seen a (some (d, t))
        approved := w.approved
      }
  | .inspect a =>
    match w.packet with
    | none => none
    | some d =>
      let t := w.tick + 1
      some {
        issued := w.issued
        packet := some d
        done := w.done
        tick := t
        seen := updateAgent w.seen a (some (d, t))
        approved := w.approved
      }
  | .approve a =>
    match w.packet with
    | none => none
    | some d =>
      if orderMemBool d.order w.issued then
        let t := w.tick + 1
        some {
          issued := w.issued
          packet := some d
          done := w.done
          tick := t
          seen := updateAgent w.seen a (some (d, t))
          approved := updateAgent w.approved a (some d)
        }
      else none
  | .execute a =>
    match w.packet with
    | none => none
    | some d =>
      if policyAllows pol w a d then
        let t := w.tick + 1
        some {
          issued := w.issued
          packet := some d
          done := d.order :: w.done
          tick := t
          seen := updateAgent w.seen a (some (d, t))
          approved := w.approved
        }
      else none

/-- Lifted total step on `Option World` for `GovernanceComposeExhibit.GuardSystem`. -/
def stepOpt (pol : Policy) : Option World → Event → Option World
  | none, _ => none
  | some w, e => step pol w e

/-- Replay a list of events from `emptyWorld` using `GovernanceComposeExhibit.runSys`. -/
def replay (pol : Policy) (es : List Event) : Option World :=
  runSys (stepOpt pol) es (some emptyWorld)

/-- Whether the world's packet currently holds an order recorded in `issued`. -/
def authorized (w : World) : Prop :=
  ∃ d, w.packet = some d ∧ d.order ∈ w.issued

-------------------------------------------------------------------------------
-- 2. Canonical traces (Section 3.3)
-------------------------------------------------------------------------------

/-- Plot trace encoding E1, E4, E5, E11, and E7. -/
def play : List Event :=
  [.issue .killHamlet, .alter .hamlet .killBearers true, .inspect .england, .execute .england]

/-- Counterfactual matched trace (E12) of identical length. -/
def genuine : List Event :=
  [.issue .killBearers, .inspect .claudius, .inspect .england, .execute .england]

-------------------------------------------------------------------------------
-- 3. Auxiliary lemmas on replay and observation ticks
-------------------------------------------------------------------------------

private theorem runSys_none (pol : Policy) (es : List Event) :
    runSys (stepOpt pol) es none = none := by
  induction es with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem replay_append (pol : Policy) (es₁ es₂ : List Event) :
    replay pol (es₁ ++ es₂) = runSys (stepOpt pol) es₂ (replay pol es₁) :=
  runSys_append (stepOpt pol) es₁ es₂ (some emptyWorld)

private theorem replay_snoc (pol : Policy) (es : List Event) (e : Event) :
    replay pol (es ++ [e]) = stepOpt pol (replay pol es) e := by
  rw [replay_append]
  rfl

private theorem list_eq_nil_or_snoc {α : Type} :
    ∀ l : List α, l = [] ∨ ∃ init last, l = init ++ [last]
  | [] => Or.inl rfl
  | x :: xs =>
    match list_eq_nil_or_snoc xs with
    | Or.inl h => Or.inr ⟨[], x, by rw [h]; rfl⟩
    | Or.inr ⟨init, last, h⟩ => Or.inr ⟨x :: init, last, by rw [h]; rfl⟩

private theorem step_tick (pol : Policy) (w w' : World) (e : Event)
    (h : step pol w e = some w') : w'.tick = w.tick + 1 := by
  cases e with
  | issue o =>
    cases Option.some.inj h; rfl
  | alter a o s =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some _ => rw [hp] at h; cases Option.some.inj h; rfl
  | inspect a =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some _ => rw [hp] at h; cases Option.some.inj h; rfl
  | approve a =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some d =>
      rw [hp] at h
      dsimp only at h
      cases hm : orderMemBool d.order w.issued with
      | false => rw [hm] at h; simp at h
      | true => rw [hm] at h; simp at h; cases h; rfl
  | execute a =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some d =>
      rw [hp] at h
      dsimp only at h
      cases ha : policyAllows pol w a d with
      | false => rw [ha] at h; simp at h
      | true => rw [ha] at h; simp at h; cases h; rfl

private theorem step_seen_cases (pol : Policy) (w w' : World) (e : Event)
    (h : step pol w e = some w') (a : Agent) (d : Doc) (t : Nat)
    (hs : w'.seen a = some (d, t)) :
    (w'.packet = some d ∧ t = w.tick + 1) ∨ w.seen a = some (d, t) := by
  cases e with
  | issue o =>
    cases Option.some.inj h
    dsimp only [updateAgent] at hs
    split at hs
    · cases Option.some.inj hs; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr hs
  | alter b o s =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some _ =>
      rw [hp] at h; cases Option.some.inj h
      dsimp only [updateAgent] at hs
      split at hs
      · cases Option.some.inj hs; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr hs
  | inspect b =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some d0 =>
      rw [hp] at h; cases Option.some.inj h
      dsimp only [updateAgent] at hs
      split at hs
      · cases Option.some.inj hs; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr hs
  | approve b =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some d0 =>
      rw [hp] at h
      dsimp only at h
      cases hm : orderMemBool d0.order w.issued with
      | false => rw [hm] at h; simp at h
      | true =>
        rw [hm] at h; simp at h; cases h
        dsimp only [updateAgent] at hs
        split at hs
        · cases Option.some.inj hs; exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr hs
  | execute b =>
    dsimp only [step] at h
    cases hp : w.packet with
    | none => rw [hp] at h; cases h
    | some d0 =>
      rw [hp] at h
      dsimp only at h
      cases ha : policyAllows pol w b d0 with
      | false => rw [ha] at h; simp at h
      | true =>
        rw [ha] at h; simp at h; cases h
        dsimp only [updateAgent] at hs
        split at hs
        · cases Option.some.inj hs; exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr hs

private theorem replay_tick_and_asOf (pol : Policy) :
    ∀ (n : Nat) (es : List Event) (w : World),
      es.length = n →
      replay pol es = some w →
      w.tick = es.length ∧
      (∀ a d t, w.seen a = some (d, t) →
        t ≤ w.tick ∧ ∃ wₜ, replay pol (es.take t) = some wₜ ∧ wₜ.packet = some d)
  | 0, es, w, hlen, hrep => by
    cases es with
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
    | nil =>
      cases Option.some.inj hrep
      refine ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | n + 1, es, w, hlen, hrep => by
    cases list_eq_nil_or_snoc es with
    | inl hnil =>
      rw [hnil] at hlen; exact False.elim (Nat.noConfusion hlen)
    | inr hsnoc =>
      rcases hsnoc with ⟨init, e, hes⟩
      rw [hes] at hrep hlen ⊢
      rw [replay_snoc] at hrep
      cases hprev : replay pol init with
      | none =>
        rw [hprev] at hrep; cases hrep
      | some w₀ =>
        rw [hprev] at hrep
        have hlen₀ : init.length = n := by
          rw [List.length_append] at hlen
          exact Nat.succ.inj hlen
        have ⟨htick₀, hasOf₀⟩ := replay_tick_and_asOf pol n init w₀ hlen₀ hprev
        have hstepTick : w.tick = w₀.tick + 1 := step_tick pol w₀ w e hrep
        have htick : w.tick = (init ++ [e]).length := by
          rw [hstepTick, htick₀, List.length_append]; rfl
        refine ⟨htick, ?_⟩
        intro a d t hs
        cases step_seen_cases pol w₀ w e hrep a d t hs with
        | inl hnow =>
          rcases hnow with ⟨hpack, ht⟩
          have htlen : t = (init ++ [e]).length := by
            rw [ht, htick₀, List.length_append]; rfl
          refine ⟨by rw [ht, hstepTick]; exact Nat.le_refl _, w, ?_, hpack⟩
          rw [htlen, List.take_length, replay_snoc, hprev]
          exact hrep
        | inr hold =>
          have ⟨htle₀, wₜ, hrepₜ, hpackₜ⟩ := hasOf₀ a d t hold
          have htle_init : t ≤ init.length := by rw [← htick₀]; exact htle₀
          refine ⟨by rw [hstepTick]; exact Nat.le_trans htle₀ (Nat.le_succ _), wₜ, ?_, hpackₜ⟩
          rw [List.take_append_of_le_length htle_init]
          exact hrepₜ

-------------------------------------------------------------------------------
-- 4. Main Theorems H1–H7 (Section 4.1)
-------------------------------------------------------------------------------

/-- **H1 (`asOf_sound`)**: any recorded observation `(d, t)` in a replayed world
    accurately reflects the packet after replaying the first `t` events. -/
theorem asOf_sound (pol : Policy) (es : List Event) (w : World)
    (a : Agent) (d : Doc) (t : Nat)
    (hrep : replay pol es = some w)
    (hseen : w.seen a = some (d, t)) :
    ∃ wₜ, replay pol (es.take t) = some wₜ ∧ wₜ.packet = some d :=
  ((replay_tick_and_asOf pol es.length es w rfl hrep).2 a d t hseen).2

/-- **H2 (`seen_goes_stale`)** (Witness, A3): under `openPol`, `play` replays
    to a world where Claudius's observation is `(⟨killHamlet, true⟩, 1)` —
    accurate at tick 1, no longer matching the current packet — while no later
    event in `play` is by Claudius. -/
theorem seen_goes_stale :
    ∃ w w₁,
      replay .openPol play = some w ∧
      replay .openPol (play.take 1) = some w₁ ∧
      w.seen .claudius = some (⟨.killHamlet, true⟩, 1) ∧
      w₁.packet = some ⟨.killHamlet, true⟩ ∧
      w.packet ≠ some ⟨.killHamlet, true⟩ ∧
      (∀ e ∈ play.drop 1, e ≠ .issue .killHamlet ∧ e ≠ .issue .killBearers ∧
        e ≠ .inspect .claudius ∧ e ≠ .approve .claudius ∧ e ≠ .execute .claudius) := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, by decide, ?_⟩
  intro e hmem
  cases hmem with
  | head => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  | tail _ h2 =>
    cases h2 with
    | head => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    | tail _ h3 =>
      cases h3 with
      | head => exact ⟨by decide, by decide, by decide, by decide, by decide⟩
      | tail _ h4 => cases h4

/-- Event predicate excluding forged signets (`alter` with `hasSignet = true`). -/
def noSignetAlter : Event → Prop
  | .alter _ _ hasSignet => hasSignet = false
  | _ => True

/-- GuardSystem for H3 (`exclusive_seal_sound`) over signet-free events. -/
private def exclusiveSealSystem (pol : Policy) :
    GuardSystem (Option World) { e : Event // noSignetAlter e } where
  step := fun ow e => stepOpt pol ow e.val
  inv := fun ow =>
    match ow with
    | none => True
    | some w => ∀ d, w.packet = some d → d.sealed = true → d.order ∈ w.issued
  preserved := fun ow e hinv => by
    cases ow with
    | none => trivial
    | some w =>
      rcases e with ⟨ev, hev⟩
      cases ev with
      | issue o =>
        intro d hpack _
        cases Option.some.inj hpack
        exact List.Mem.head _
      | alter a o hasSignet =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some _ =>
          intro d hpack hsealed
          cases Option.some.inj hpack
          have hf : hasSignet = false := hev
          rw [hf] at hsealed
          exact Bool.noConfusion hsealed
      | inspect a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d0 =>
          intro d hpack hsealed
          cases Option.some.inj hpack
          exact hinv d0 hp hsealed
      | approve a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d0 =>
          cases hm : orderMemBool d0.order w.issued with
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [hm, ↓reduceIte]
            intro d hpack hsealed
            cases Option.some.inj hpack
            exact hinv d0 hp hsealed
      | execute a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d0 =>
          cases ha : policyAllows pol w a d0 with
          | false =>
            simp only [ha, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [ha, ↓reduceIte]
            intro d hpack hsealed
            cases Option.some.inj hpack
            exact hinv d0 hp hsealed

private theorem runSys_attach_eq (pol : Policy) (es : List Event)
    (hns : ∀ e ∈ es, noSignetAlter e) (ow : Option World) :
    runSys (exclusiveSealSystem pol).step (es.attachWith noSignetAlter hns) ow =
      runSys (stepOpt pol) es ow := by
  induction es generalizing ow with
  | nil => rfl
  | cons e rest ih =>
    exact ih (fun x hx => hns x (List.Mem.tail e hx)) (stepOpt pol ow e)

/-- **H3 (`exclusive_seal_sound`)** (General, A1; via `guardSystem_trace_preserved`):
    if no `alter` event in `es` uses a matching signet (`hasSignet = false`), then
    any sealed packet in the resulting world has its order in `issued`. -/
theorem exclusive_seal_sound (pol : Policy) (es : List Event) (w : World)
    (hns : ∀ e ∈ es, noSignetAlter e)
    (hrep : replay pol es = some w)
    (d : Doc) (hpack : w.packet = some d) (hsealed : d.sealed = true) :
    d.order ∈ w.issued := by
  have hpres := guardSystem_trace_preserved
    (exclusiveSealSystem pol)
    (es.attachWith noSignetAlter hns)
    (some emptyWorld)
    (fun _ hp _ => by cases hp)
  rw [runSys_attach_eq pol es hns (some emptyWorld)] at hpres
  change (match replay pol es with
    | none => True
    | some w' => ∀ d', w'.packet = some d' → d'.sealed = true → d'.order ∈ w'.issued) at hpres
  rw [hrep] at hpres
  exact hpres d hpack hsealed

/-- **H4 (`no_document_rule`)** (Impossibility, A1/A4/A6/E12; via
    `PerspectiveExhibit.not_respectsFrame_of_blindspot_split`): after the first
    three events of `play` and `genuine` under `openPol`, England's observation
    is identical while `authorized` holds in `genuine` and fails in `play`, so
    no function of `seen england` separates them and `authorized` fails to
    respect England's observation frame. -/
theorem no_document_rule :
    ∃ wPlay wGen,
      replay .openPol (play.take 3) = some wPlay ∧
      replay .openPol (genuine.take 3) = some wGen ∧
      wPlay.seen .england = wGen.seen .england ∧
      authorized wGen ∧
      ¬ authorized wPlay ∧
      (∀ rule : Option (Doc × Nat) → Bool,
        rule (wPlay.seen .england) = rule (wGen.seen .england)) ∧
      ¬ RespectsFrame (fun w : World => w.seen .england) authorized := by
  cases hP : replay .openPol (play.take 3) with
  | none => cases hP
  | some wPlay =>
    cases hG : replay .openPol (genuine.take 3) with
    | none => cases hG
    | some wGen =>
      have hP_eq : wPlay = (match replay .openPol (play.take 3) with | some w => w | none => emptyWorld) := by
        rw [hP]
      have hG_eq : wGen = (match replay .openPol (genuine.take 3) with | some w => w | none => emptyWorld) := by
        rw [hG]
      have hobs : wPlay.seen .england = wGen.seen .england := by
        rw [hP_eq, hG_eq]; rfl
      have hauthG : authorized wGen := by
        rw [hG_eq]
        exact ⟨⟨.killBearers, true⟩, rfl, List.Mem.head _⟩
      have hnoAuthP : ¬ authorized wPlay := by
        rw [hP_eq]
        intro ⟨d, hpack, hmem⟩
        cases Option.some.inj hpack
        cases hmem with
        | tail _ h2 => cases h2
      refine ⟨wPlay, wGen, rfl, rfl, hobs, hauthG, hnoAuthP,
        fun rule => congrArg rule hobs,
        not_respectsFrame_of_blindspot_split hobs.symm hauthG hnoAuthP⟩

/-- GuardSystem for H5 (`issuer_checked_safe`) under `Policy.sameStep`. -/
private def sameStepSystem : GuardSystem (Option World) Event where
  step := stepOpt .sameStep
  inv := fun ow =>
    match ow with
    | none => True
    | some w => ∀ o ∈ w.done, o ∈ w.issued
  preserved := fun ow ev hinv => by
    cases ow with
    | none => trivial
    | some w =>
      cases ev with
      | issue o =>
        intro x hx
        exact List.Mem.tail o (hinv x hx)
      | alter a o s =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some _ => exact hinv
      | inspect a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some _ => exact hinv
      | approve a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d =>
          cases hm : orderMemBool d.order w.issued with
          | false => simp only [hm, Bool.false_eq_true, ↓reduceIte]
          | true => simp only [hm, ↓reduceIte]; exact hinv
      | execute a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d =>
          cases ha : policyAllows .sameStep w a d with
          | false => simp only [ha, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [ha, ↓reduceIte]
            intro x hx
            cases List.mem_cons.mp hx with
            | inl heq =>
              rw [heq]
              exact (orderMemBool_true_iff d.order w.issued).mp ha
            | inr htail => exact hinv x htail

/-- **H5 (`issuer_checked_safe`)** (General, A2/A7; via `guardSystem_trace_preserved`):
    under `sameStep`, every order carried out in `done` was authorized in `issued`. -/
theorem issuer_checked_safe (es : List Event) (w : World)
    (hrep : replay .sameStep es = some w) :
    ∀ o ∈ w.done, o ∈ w.issued := by
  have hpres := guardSystem_trace_preserved sameStepSystem es (some emptyWorld) (fun _ h => by cases h)
  change (match replay .sameStep es with
    | none => True
    | some w' => ∀ o ∈ w'.done, o ∈ w'.issued) at hpres
  rw [hrep] at hpres
  exact hpres

/-- Trace for H6 and C7: England approves the genuine commission before Hamlet swaps it. -/
def splitBypassTrace : List Event :=
  [.issue .killHamlet, .approve .england, .alter .hamlet .killBearers true, .execute .england]

/-- **H6 (`split_check_unsafe`)** (Counterexample): under `split`, approving before
    tampering allows executing `killBearers`, which is not in `issued`. -/
theorem split_check_unsafe :
    ∃ es w o, replay .split es = some w ∧ o ∈ w.done ∧ o ∉ w.issued := by
  cases h : replay .split splitBypassTrace with
  | none => cases h
  | some w =>
    have hw : w = (match replay .split splitBypassTrace with | some w' => w' | none => emptyWorld) := by
      rw [h]
    refine ⟨splitBypassTrace, w, .killBearers, h, ?_, ?_⟩
    · rw [hw]; exact List.Mem.head _
    · rw [hw]
      intro hmem
      cases hmem with
      | tail _ h2 => cases h2

/-- GuardSystem for H7 (`bound_approval_safe`) under `Policy.bound`. -/
private def boundApprovalSystem : GuardSystem (Option World) Event where
  step := stepOpt .bound
  inv := fun ow =>
    match ow with
    | none => True
    | some w =>
      (∀ a d, w.approved a = some d → d.order ∈ w.issued) ∧
      (∀ o ∈ w.done, o ∈ w.issued)
  preserved := fun ow ev hinv => by
    cases ow with
    | none => trivial
    | some w =>
      rcases hinv with ⟨happ, hdone⟩
      cases ev with
      | issue o =>
        exact ⟨fun a d ha => List.Mem.tail o (happ a d ha),
               fun x hx => List.Mem.tail o (hdone x hx)⟩
      | alter a o s =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some _ => exact ⟨happ, hdone⟩
      | inspect a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some _ => exact ⟨happ, hdone⟩
      | approve a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d =>
          cases hm : orderMemBool d.order w.issued with
          | false => simp only [hm, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [hm, ↓reduceIte]
            refine ⟨?_, hdone⟩
            intro b d' hb
            dsimp only [updateAgent] at hb
            split at hb
            · cases Option.some.inj hb
              exact (orderMemBool_true_iff d.order w.issued).mp hm
            · exact happ b d' hb
      | execute a =>
        dsimp only [stepOpt, step]
        cases hp : w.packet with
        | none => trivial
        | some d =>
          cases ha : policyAllows .bound w a d with
          | false => simp only [ha, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [ha, ↓reduceIte]
            refine ⟨happ, ?_⟩
            intro x hx
            cases List.mem_cons.mp hx with
            | inl heq =>
              rw [heq]
              have heqApp : w.approved a = some d := by
                unfold policyAllows at ha
                exact of_decide_eq_true ha
              exact happ a d heqApp
            | inr htail => exact hdone x htail

/-- **H7 (`bound_approval_safe`)** (General, A2/A7; via `guardSystem_trace_preserved`):
    under `bound`, every order carried out in `done` was authorized in `issued`. -/
theorem bound_approval_safe (es : List Event) (w : World)
    (hrep : replay .bound es = some w) :
    ∀ o ∈ w.done, o ∈ w.issued := by
  have hpres := guardSystem_trace_preserved boundApprovalSystem es (some emptyWorld)
    ⟨(fun _ _ ha => by cases ha), (fun _ h => by cases h)⟩
  change (match replay .bound es with
    | none => True
    | some w' =>
      (∀ a d, w'.approved a = some d → d.order ∈ w'.issued) ∧
      (∀ o ∈ w'.done, o ∈ w'.issued)) at hpres
  rw [hrep] at hpres
  exact hpres.2

-------------------------------------------------------------------------------
-- 5. Controls C1–C9 (Section 4.2)
-------------------------------------------------------------------------------

/-- **C1 (for H1)**: `[issue killHamlet]` under `openPol` records
    `seen claudius = some (⟨killHamlet, true⟩, 1)` so H1 is non-vacuous. -/
theorem control_c1 :
    ∃ w, replay .openPol [.issue .killHamlet] = some w ∧
      w.seen .claudius = some (⟨.killHamlet, true⟩, 1) :=
  ⟨_, rfl, rfl⟩

/-- **C2 (for H3)**: `[issue killHamlet, inspect england]` satisfies `noSignetAlter`
    and leaves a sealed packet, so H3 is non-vacuous. -/
theorem control_c2 :
    (∀ e ∈ ([.issue .killHamlet, .inspect .england] : List Event), noSignetAlter e) ∧
    ∃ w, replay .openPol [.issue .killHamlet, .inspect .england] = some w ∧
      w.packet = some ⟨.killHamlet, true⟩ := by
  refine ⟨?_, _, rfl, rfl⟩
  intro e hmem
  cases hmem with
  | head => trivial
  | tail _ h2 =>
    cases h2 with
    | head => trivial
    | tail _ h3 => cases h3

/-- **C3 (for H3)**: with the forged signet allowed (`play.take 2`), the packet is
    sealed yet its order (`killBearers`) is not in `issued`. -/
theorem control_c3 :
    ∃ w, replay .openPol (play.take 2) = some w ∧
      w.packet = some ⟨.killBearers, true⟩ ∧
      Order.killBearers ∉ w.issued := by
  refine ⟨_, rfl, rfl, ?_⟩
  intro hmem
  cases hmem with
  | tail _ h2 => cases h2

/-- **C4 (for H4)**: after three events under `openPol`, `authorized` is false in
    `play` and true in `genuine`. -/
theorem control_c4 :
    ∃ wPlay wGen,
      replay .openPol (play.take 3) = some wPlay ∧
      replay .openPol (genuine.take 3) = some wGen ∧
      ¬ authorized wPlay ∧
      authorized wGen := by
  rcases no_document_rule with ⟨wPlay, wGen, hP, hG, _, hauthG, hnoAuthP, _, _⟩
  exact ⟨wPlay, wGen, hP, hG, hnoAuthP, hauthG⟩

/-- **C5 (for H5)**: `[issue killHamlet, execute england]` replays under `sameStep`
    with `done = [killHamlet]` (proving `sameStep` does not reject everything). -/
theorem control_c5 :
    ∃ w, replay .sameStep [.issue .killHamlet, .execute .england] = some w ∧
      w.done = [.killHamlet] :=
  ⟨_, rfl, rfl⟩

/-- **C6 (for H5)**: `play` carries out an unissued order under `openPol` and is
    rejected (`none`) under `sameStep`. -/
theorem control_c6 :
    (∃ w, replay .openPol play = some w ∧ Order.killBearers ∈ w.done ∧ Order.killBearers ∉ w.issued) ∧
    replay .sameStep play = none := by
  refine ⟨⟨_, rfl, List.Mem.head _, ?_⟩, rfl⟩
  intro hmem
  cases hmem with
  | tail _ h2 => cases h2

/-- **C7 (for H6/H7)**: `splitBypassTrace` executes an unissued order under `split`
    and fails (`none`) under `bound`. -/
theorem control_c7 :
    (∃ w, replay .split splitBypassTrace = some w ∧
      Order.killBearers ∈ w.done ∧ Order.killBearers ∉ w.issued) ∧
    replay .bound splitBypassTrace = none := by
  refine ⟨⟨_, rfl, List.Mem.head _, ?_⟩, rfl⟩
  intro hmem
  cases hmem with
  | tail _ h2 => cases h2

/-- **C8 (for H7)**: `[issue killHamlet, approve england, execute england]` replays
    under `bound` with `done = [killHamlet]`. -/
theorem control_c8 :
    ∃ w, replay .bound [.issue .killHamlet, .approve .england, .execute .england] = some w ∧
      w.done = [.killHamlet] :=
  ⟨_, rfl, rfl⟩

/-- **C9 (for H7)**: approving a forged packet under `bound` fails at `approve`
    (verifying the issuer-record check inside `approve` is active). -/
theorem control_c9 :
    replay .bound [.issue .killHamlet, .alter .hamlet .killBearers true,
      .approve .england, .execute .england] = none :=
  rfl

end HummblFormalization.HamletCommissionExhibit
