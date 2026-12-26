import Init
import HummblFormalization.Logic.MinimalLogic
import HummblFormalization.Logic.IntuitionisticTheorems

/-!
# Base120 IN8 Semantics — Contrapositive Reasoning (with IN6 Binding)

Deepened formal semantics for Base120 **IN8 (Contrapositive Reasoning)** with
an explicit binding for **IN6 (Inverse / Proof by Contradiction)** following
the proposed eight-point acceptance rule in
`docs/research/2026-12-23-base120-model-semantics-prior-art.md` section 3.
This file sits beside the untouched
breadth-wave stubs `HummblFormalization/Base120_IN8.lean` and
`HummblFormalization/Base120_IN6.lean`, linked via `parent_ids` to
`base120-in8-defined` and `base120-in6-defined`.

## Binding (Point 1)

* **Public definitions** (Base120 registry v1.0.0, <https://hummbl-base120.pages.dev/>,
  checked 2026-12-23):
  - **IN8:** *"Use logical equivalence that if A then B equals if not B then not A."*
  - **IN6:** *"Assume a claim is false, derive logical impossibility, thus proving the claim true."*
* **Source hashes** (`hummbl-io/base120` commit `98a8c99`):
  - `Base120_Canonical_Model_Registry.yaml` — git blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`
  - `base120/operators/inv/in8.py` — git blob `1fec18afb98b20deec3037c4d2e8fdd689063c32`
  - `base120/operators/inv/in6.py` — git blob `9b36c2b3d00f7e69e64b1f495cf4ec9f85e8806f`
* **Operator reading:** IN8's procedure uses forward contraposition (already
  proved in `Logic.Theorems.contraposition`) and step 4 (a failed
  contrapositive refutes the implication), both of which hold constructively in
  minimal logic. Returning from `¬B → ¬A` to `A → B` requires classical Boolean
  semantics (`converseContra_bool_valid` vs `converseContra_not_derivable`).
  Pitfall 1 warns against confusing contrapositive with converse; pitfall 3
  warns against applying contraposition to probabilistic frequency claims.

## Main results (Points 2–5)

* **Carrier:** minimal propositional proof system `Derivation`, Boolean
  valuations `eval`, three-valued Gödel semantics `G3` (`evalF`), and a finite
  contingency table for frequency proportions.
* **Success theorems (general):**
  - `step4_derivable`: `¬(¬q → ¬p) → ¬(p → q)` is derivable in minimal logic
    for all `p, q` (matching IN8 step 4; forward contraposition is already
    proved as `Logic.Theorems.contraposition`).
  - `converseContra_bool_valid`: for **all** formulas `p, q`,
    `(¬q → ¬p) → (p → q)` holds in every Boolean valuation (classical
    equivalence).
  - `in6_reductio_bool_valid` and `in6_semantic_reductio`: for **all** formulas
    `p`, classical reductio `¬¬p → p` holds in every Boolean valuation, and if
    `neg p :: Γ` derives `⊥` then every Boolean model of `Γ` satisfies `p`
    (formalizing IN6's conclusion that the claim holds after refuting its
    negation).
  - `no_contradiction_of_model`: any consistent premise set satisfied by a
    Boolean model cannot derive `⊥` (IN6 pitfall 3: tension is not contradiction).
* **Limits & needed-hypothesis witnesses:**
  - `converseContra_not_derivable` (needed-hypothesis witness for classical
    semantics in IN8): `(¬q → ¬p) → (p → q)` is NOT derivable in minimal logic
    (3-valued `G3` countermodel).
  - `in6_reductio_not_derivable` (needed-hypothesis witness for classical
    semantics in IN6): `¬¬p → p` is NOT derivable in minimal logic
    (`Logic.Minimal.dne_not_derivable`).
  - `converse_not_valid` and `converse_not_derivable` (IN8 pitfall 1):
    `(p → q) → (q → p)` fails both classically and in minimal logic.
  - `frequency_contrapositive_fails` (concrete worked example, IN8 pitfall 3):
    with counts `(90, 10, 0, 1)`, `B` holds in 90% of `A`-cases (`9/10`), yet
    `¬A` holds in under 10% of `¬B`-cases (`1/11`).
  - `inconsistent_premises_derive_falsum` (needed-hypothesis witness for
    `no_contradiction_of_model`): dropping satisfiability (`[a, ¬a]`) allows
    deriving `⊥`.

## What this is NOT (Points 6 & 8)

* Constructive non-derivability (`converseContra_not_derivable`,
  `in6_reductio_not_derivable`, `converse_not_derivable`) is proved against
  this repository's minimal propositional calculus (`Logic.MinimalLogic`) only;
  full intuitionistic logic (with `exfalso`) is not modelled in this module.
* Unformalized IN8 steps and pitfalls (`in8.py`): step 3 (empirically testing
  the contrapositive), step 5 (finding hidden assumptions in causal claims),
  pitfall 2 (empirical/evidential asymmetry, e.g., Hempel's ravens paradox /
  confirmation theory), and pitfall 4 (stating the contrapositive without
  empirically testing it).
* Unformalized IN6 steps and pitfalls (`in6.py`): step 3 (deriving consequences
  of the negation in non-formal domains), step 4 (finding contradictions with
  external empirical facts rather than deductive `⊥`), pitfall 1 (assuming the
  negation unfaithfully), pitfall 2 (deriving consequences that do not follow),
  and pitfall 4 (applying proof by contradiction to empirical claims where true
  logical impossibility is unlikely).
* `frequency_contrapositive_fails`, `converse_not_valid`, and
  `inconsistent_premises_derive_falsum` are concrete worked witnesses.
* **No benefit claim:** these theorems characterize one formal reading of IN8
  and IN6; they make no empirical claim that applying them improves decisions.
* Init-only (+ `Logic.MinimalLogic` and `Logic.IntuitionisticTheorems`, no
  Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace HummblFormalization.Base120.Semantics.IN8

open HummblFormalization.Logic
open HummblFormalization.Logic.Theorems (neg hyp contraposition)
open HummblFormalization.Logic.Peirce (G3)
open HummblFormalization.Logic.Minimal (evalF evalF_sound_strong)

/-- IN8 Step 4 (general, constructive): `¬(¬q → ¬p) → ¬(p → q)` is derivable
    in minimal logic for all formulas `p, q`. -/
theorem step4_derivable (p q : Formula) :
    Derivation [] (.imp (neg (.imp (neg q) (neg p))) (neg (.imp p q))) :=
  .impIntro (.impIntro
    (.modusPonens (hyp (φ := neg (.imp (neg q) (neg p))) (by simp))
      (.impIntro (.impIntro
        (.modusPonens (hyp (φ := neg q) (by simp))
          (.modusPonens (hyp (φ := .imp p q) (by simp)) (hyp (φ := p) (by simp))))))))

/-- Reverse contraposition schema `(¬q → ¬p) → (p → q)` on `p = atom 1`, `q = atom 0`. -/
def converseContra : Formula :=
  .imp (.imp (neg (.atom 0)) (neg (.atom 1))) (.imp (.atom 1) (.atom 0))

/-- Limit & needed-hypothesis witness: the reverse half of IN8's "logical
    equivalence" is NOT derivable in minimal logic (`G3` countermodel). -/
theorem converseContra_not_derivable : ¬ Derivation [] converseContra := by
  intro hderiv
  let f : G3 := .one
  let v : Nat → G3 := fun n => if n = 1 then .one else .half
  have hb : ∀ ψ ∈ ([] : List Formula), G3.one ≤ evalF f v ψ := by
    intro ψ h; cases h
  have h1 := evalF_sound_strong hderiv f v G3.one hb
  have h2 : evalF f v converseContra = G3.half := by
    simp [converseContra, neg, evalF, v, f]
    decide
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- Classical success theorem (general over all formulas and Boolean valuations):
    reverse contraposition `(¬q → ¬p) → (p → q)` holds classically. -/
theorem converseContra_bool_valid (p q : Formula) (v : Valuation) :
    eval v (.imp (.imp (neg q) (neg p)) (.imp p q)) = true := by
  cases hp : eval v p <;> cases hq : eval v q <;> simp [eval, hp, hq]

/-- Pitfall 1 (contrapositive vs converse): `(p → q) → (q → p)`. -/
def converse : Formula := .imp (.imp (.atom 1) (.atom 0)) (.imp (.atom 0) (.atom 1))

/-- Concrete countermodel (pitfall 1): the converse is not Boolean-valid. -/
theorem converse_not_valid : ∃ v : Valuation, eval v converse = false :=
  ⟨fun n => if n = 0 then true else false, by decide⟩

/-- Limit (pitfall 1): the converse is not derivable in minimal logic. -/
theorem converse_not_derivable : ¬ Derivation [] converse := by
  intro h
  obtain ⟨v, hv⟩ := converse_not_valid
  have := derivation_sound h v (by intro φ hφ; cases hφ)
  rw [hv] at this
  exact absurd this (by decide)

/-- Concrete contingency table for pitfall 3 (`table a b` counts `A = a, B = b`). -/
def table : Bool → Bool → Nat
  | true, true => 90
  | true, false => 10
  | false, true => 0
  | false, false => 1

/-- Concrete worked example (pitfall 3): `B` holds in `9/10` of `A`-cases, yet
    `¬A` holds in only `1/11` (< `1/10`) of `¬B`-cases. -/
theorem frequency_contrapositive_fails :
    9 * (table true true + table true false) ≤ 10 * table true true ∧
      10 * table false false < table true false + table false false := by
  decide

/-! ## IN6 binding (Inverse / Proof by Contradiction) -/

/-- IN6 classical success theorem (general): assuming `¬p` and deriving `⊥`
    establishes `p` in every Boolean valuation (`¬¬p → p`, reductio ad absurdum). -/
theorem in6_reductio_bool_valid (p : Formula) (v : Valuation) :
    eval v (.imp (neg (neg p)) p) = true := by
  cases hp : eval v p <;> simp [eval, hp]

/-- IN6 semantic rule (general): if `Γ` together with `¬p` derives `⊥`, then
    every Boolean model of `Γ` satisfies `p`. -/
theorem in6_semantic_reductio {Γ : List Formula} {p : Formula}
    (h : Derivation (neg p :: Γ) .falsum) (v : Valuation) (hv : Satisfies v Γ) :
    eval v p = true := by
  cases hp : eval v p with
  | true => rfl
  | false =>
    have hv' : Satisfies v (neg p :: Γ) := by
      intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hmem
      · simp [eval, hp]
      · exact hv ψ hmem
    have hbot := derivation_sound h v hv'
    exact absurd hbot (by simp [eval])

/-- IN6 constructive limit (needed-hypothesis witness for classical semantics):
    reductio `¬¬p → p` is NOT derivable in minimal logic (`Minimal.dne_not_derivable`). -/
theorem in6_reductio_not_derivable :
    ¬ Derivation [] (.imp (neg (neg (.atom 0))) (.atom 0)) :=
  HummblFormalization.Logic.Minimal.dne_not_derivable

/-- IN6 pitfall 3 (general): any premise set `Γ` satisfied by a Boolean
    valuation cannot derive `⊥` (tension is not logical contradiction). -/
theorem no_contradiction_of_model {Γ : List Formula} {v : Valuation}
    (hv : Satisfies v Γ) : ¬ Derivation Γ .falsum := by
  intro h
  have := derivation_sound h v hv
  exact absurd this (by simp [eval])

/-- Needed-hypothesis witness (Point 5 for IN6): dropping satisfiability
    (`[a, ¬a]`) allows deriving `⊥`. -/
theorem inconsistent_premises_derive_falsum :
    Derivation [.atom 0, neg (.atom 0)] .falsum :=
  .modusPonens (p := .atom 0) (.assumption (by simp)) (.assumption (by simp))

end HummblFormalization.Base120.Semantics.IN8
