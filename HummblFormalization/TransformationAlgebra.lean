import Init

/-!
# Transformation algebra — Base120 Hexad program monoid and sound rewrite normalization

Formalization exhibit for HUMMBL Transformation algebra (`MISSION.md`:
"Transformation algebra"). Models Base120 Hexad operator programs
(`Program := List HexadOp` over `P, IN, CO, DE, RE, SY`), abstract interpreter
semantics, invariant preservation, observational congruence, a single-pass
cascading rewrite normalizer (`normalize`) collapsing `IN · IN → []`,
`P · P → P`, and `CO · DE → []` with soundness and length bounds, and a
concrete lawful model witnessing non-commutativity of `P` and `IN` alongside
one-sided section-retraction of `CO`/`DE`.

## Main results

1. **Free Hexad program monoid & interpreter semantics**: `evalProgram` is a
   monoid homomorphism over program concatenation (`evalProgram_nil`,
   `evalProgram_append`, `evalProgram_assoc`), respects repeated execution
   (`evalProgram_repeat_add`), preserves step-level invariants
   (`evalProgram_preserves_invariant`), and obeys observational context
   congruence (`evalProgram_context_congruence`).
2. **Sound cascading rewrite normalizer**: under any interpreter satisfying
   `AlgebraicLaws` (`IN` involutive, `P` idempotent, `DE` left-inverse of `CO`),
   `normalize` preserves program semantics identically on every state
   (`normalize_sound`), never increases program length (`normalize_length_le`),
   and collapses nested patterns (`normalize_cascading_example`:
   `[CO, IN, IN, DE] ↦ []`, `normalize_idempotent_persp_example`:
   `[P, P, P] ↦ [P]`).
3. **Canonical Hexad cycle**: `hexadCycle` has length `6` (`hexadCycle_length`)
   and covers all six Base120 families (`hexadCycle_covers_all`).
4. **Concrete consistent model & separation witnesses**:
   * `demoInterpreter` on `Bool × Nat` satisfies all three `AlgebraicLaws`
     (`demoInterpreter_lawful`), proving the axiom set is non-vacuous.
   * `P` and `IN` do not commute (`demoInterpreter_P_IN_noncomm`).
   * `DE` after `CO` is identity, yet `CO` after `DE` is not identity at `0`
     (`demoInterpreter_CO_DE_not_two_sided_inverse`), confirming genuine
     one-sided section-retraction behavior.

## What this is NOT

* Not a unique `World → World` semantics for all 120 Base120 cognitive models
  or a proof that every cognitive interpretation of `P`, `IN`, `CO`, `DE`
  obeys `AlgebraicLaws` (the laws are an explicit interface hypothesis).
* Not a confluent Knuth–Bendix completion of arbitrary domain-specific rewrite
  rules.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.TransformationAlgebra

-------------------------------------------------------------------------------
-- 1. Base120 Hexad operator alphabet & program monoid semantics
-------------------------------------------------------------------------------

/-- Canonical six-family Base120 Hexad operator alphabet. -/
inductive HexadOp where
  | P
  | IN
  | CO
  | DE
  | RE
  | SY

/-- A finite sequential program of Hexad operators. -/
abbrev Program := List HexadOp

/-- An operational interpreter assigning a total state transition to each Hexad operator. -/
structure Interpreter (S : Type) where
  step : HexadOp → S → S

/-- Left-to-right sequential evaluation of a Hexad program under interpreter `I`. -/
def evalProgram {S : Type} (I : Interpreter S) : Program → S → S
  | [], s => s
  | op :: rest, s => evalProgram I rest (I.step op s)

/-- Repeat a program `n` times sequentially. -/
def repeatProgram : Nat → Program → Program
  | 0, _ => []
  | n + 1, p => p ++ repeatProgram n p

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem evalProgram_nil {S : Type} (I : Interpreter S) (s : S) :
    evalProgram I [] s = s :=
  rfl

theorem evalProgram_singleton {S : Type} (I : Interpreter S) (op : HexadOp) (s : S) :
    evalProgram I [op] s = I.step op s :=
  rfl

/-- Program evaluation is a monoid homomorphism over list concatenation. -/
theorem evalProgram_append {S : Type} (I : Interpreter S) (p q : Program) (s : S) :
    evalProgram I (p ++ q) s = evalProgram I q (evalProgram I p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (I.step op s)

theorem evalProgram_assoc {S : Type} (I : Interpreter S) (p q r : Program) (s : S) :
    evalProgram I ((p ++ q) ++ r) s = evalProgram I (p ++ (q ++ r)) s := by
  rw [list_append_assoc]

/-- Step-level invariants lift inductively to arbitrary Hexad programs. -/
theorem evalProgram_preserves_invariant {S : Type} (I : Interpreter S) (Inv : S → Prop)
    (hstep : ∀ op s, Inv s → Inv (I.step op s)) (p : Program) (s : S) (hs : Inv s) :
    Inv (evalProgram I p s) := by
  induction p generalizing s with
  | nil => exact hs
  | cons op rest ih => exact ih (I.step op s) (hstep op s hs)

theorem evalProgram_repeat_add {S : Type} (I : Interpreter S)
    (m n : Nat) (p : Program) (s : S) :
    evalProgram I (repeatProgram (m + n) p) s =
    evalProgram I (repeatProgram n p) (evalProgram I (repeatProgram m p) s) := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m' ih =>
    rw [Nat.succ_add]
    change evalProgram I (p ++ repeatProgram (m' + n) p) s =
      evalProgram I (repeatProgram n p) (evalProgram I (p ++ repeatProgram m' p) s)
    rw [evalProgram_append, evalProgram_append]
    exact ih (evalProgram I p s)

/-- Observational equivalence between two programs under interpreter `I`. -/
def ProgramEquiv {S : Type} (I : Interpreter S) (p₁ p₂ : Program) : Prop :=
  ∀ s, evalProgram I p₁ s = evalProgram I p₂ s

/-- Observational equivalence is a congruence under arbitrary left/right program contexts. -/
theorem evalProgram_context_congruence {S : Type} (I : Interpreter S)
    {p₁ p₂ : Program} (heq : ProgramEquiv I p₁ p₂)
    (pre post : Program) (s : S) :
    evalProgram I (pre ++ p₁ ++ post) s = evalProgram I (pre ++ p₂ ++ post) s := by
  rw [evalProgram_append, evalProgram_append, evalProgram_append, evalProgram_append]
  rw [heq (evalProgram I pre s)]

-------------------------------------------------------------------------------
-- 2. Algebraic laws & sound cascading rewrite normalizer
-------------------------------------------------------------------------------

/-- Explicit algebraic interface hypotheses for rewrite normalization:
    involutive `IN`, idempotent `P`, and `DE` left-inverse of `CO`. -/
structure AlgebraicLaws {S : Type} (I : Interpreter S) : Prop where
  inv_involutive : ∀ s, I.step HexadOp.IN (I.step HexadOp.IN s) = s
  persp_idempotent : ∀ s, I.step HexadOp.P (I.step HexadOp.P s) = I.step HexadOp.P s
  de_after_co : ∀ s, I.step HexadOp.DE (I.step HexadOp.CO s) = s

/-- Stack-assisted reduction step pushing `op` onto an already-normalized tail. -/
def pushNorm (op : HexadOp) : Program → Program
  | [] => [op]
  | HexadOp.IN :: rest =>
    match op with
    | HexadOp.IN => rest
    | HexadOp.P => HexadOp.P :: HexadOp.IN :: rest
    | HexadOp.CO => HexadOp.CO :: HexadOp.IN :: rest
    | HexadOp.DE => HexadOp.DE :: HexadOp.IN :: rest
    | HexadOp.RE => HexadOp.RE :: HexadOp.IN :: rest
    | HexadOp.SY => HexadOp.SY :: HexadOp.IN :: rest
  | HexadOp.P :: rest =>
    match op with
    | HexadOp.P => HexadOp.P :: rest
    | HexadOp.IN => HexadOp.IN :: HexadOp.P :: rest
    | HexadOp.CO => HexadOp.CO :: HexadOp.P :: rest
    | HexadOp.DE => HexadOp.DE :: HexadOp.P :: rest
    | HexadOp.RE => HexadOp.RE :: HexadOp.P :: rest
    | HexadOp.SY => HexadOp.SY :: HexadOp.P :: rest
  | HexadOp.DE :: rest =>
    match op with
    | HexadOp.CO => rest
    | HexadOp.P => HexadOp.P :: HexadOp.DE :: rest
    | HexadOp.IN => HexadOp.IN :: HexadOp.DE :: rest
    | HexadOp.DE => HexadOp.DE :: HexadOp.DE :: rest
    | HexadOp.RE => HexadOp.RE :: HexadOp.DE :: rest
    | HexadOp.SY => HexadOp.SY :: HexadOp.DE :: rest
  | HexadOp.CO :: rest => op :: HexadOp.CO :: rest
  | HexadOp.RE :: rest => op :: HexadOp.RE :: rest
  | HexadOp.SY :: rest => op :: HexadOp.SY :: rest

/-- Single-pass right-to-left cascading normalizer over Hexad programs. -/
def normalize : Program → Program
  | [] => []
  | op :: rest => pushNorm op (normalize rest)

theorem pushNorm_sound {S : Type} {I : Interpreter S} (hlaws : AlgebraicLaws I)
    (op : HexadOp) (acc : Program) (s : S) :
    evalProgram I (pushNorm op acc) s = evalProgram I acc (I.step op s) := by
  cases acc with
  | nil => rfl
  | cons hd rest =>
    cases hd with
    | IN =>
      cases op with
      | IN =>
        change evalProgram I rest s = evalProgram I rest (I.step HexadOp.IN (I.step HexadOp.IN s))
        rw [hlaws.inv_involutive s]
      | P => rfl
      | CO => rfl
      | DE => rfl
      | RE => rfl
      | SY => rfl
    | P =>
      cases op with
      | P =>
        change evalProgram I rest (I.step HexadOp.P s) =
          evalProgram I rest (I.step HexadOp.P (I.step HexadOp.P s))
        rw [hlaws.persp_idempotent s]
      | IN => rfl
      | CO => rfl
      | DE => rfl
      | RE => rfl
      | SY => rfl
    | DE =>
      cases op with
      | CO =>
        change evalProgram I rest s = evalProgram I rest (I.step HexadOp.DE (I.step HexadOp.CO s))
        rw [hlaws.de_after_co s]
      | P => rfl
      | IN => rfl
      | DE => rfl
      | RE => rfl
      | SY => rfl
    | CO => rfl
    | RE => rfl
    | SY => rfl

/-- Normalizer semantic soundness: `normalize p` evaluates identically to `p` on
    every state under any interpreter obeying `AlgebraicLaws`. -/
theorem normalize_sound {S : Type} {I : Interpreter S} (hlaws : AlgebraicLaws I)
    (p : Program) (s : S) :
    evalProgram I (normalize p) s = evalProgram I p s := by
  induction p generalizing s with
  | nil => rfl
  | cons op rest ih =>
    unfold normalize
    rw [pushNorm_sound hlaws op (normalize rest) s]
    exact ih (I.step op s)

theorem pushNorm_length_le (op : HexadOp) (acc : Program) :
    (pushNorm op acc).length ≤ acc.length + 1 := by
  cases acc with
  | nil => exact Nat.le_refl 1
  | cons hd rest =>
    cases hd with
    | IN =>
      cases op with
      | IN => exact Nat.le_trans (Nat.le_succ rest.length) (Nat.le_succ (rest.length + 1))
      | P => exact Nat.le_refl _
      | CO => exact Nat.le_refl _
      | DE => exact Nat.le_refl _
      | RE => exact Nat.le_refl _
      | SY => exact Nat.le_refl _
    | P =>
      cases op with
      | P => exact Nat.le_succ (rest.length + 1)
      | IN => exact Nat.le_refl _
      | CO => exact Nat.le_refl _
      | DE => exact Nat.le_refl _
      | RE => exact Nat.le_refl _
      | SY => exact Nat.le_refl _
    | DE =>
      cases op with
      | CO => exact Nat.le_trans (Nat.le_succ rest.length) (Nat.le_succ (rest.length + 1))
      | P => exact Nat.le_refl _
      | IN => exact Nat.le_refl _
      | DE => exact Nat.le_refl _
      | RE => exact Nat.le_refl _
      | SY => exact Nat.le_refl _
    | CO => exact Nat.le_refl _
    | RE => exact Nat.le_refl _
    | SY => exact Nat.le_refl _

/-- Strict non-expansion: normalization never increases program length. -/
theorem normalize_length_le (p : Program) :
    (normalize p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons op rest ih =>
    unfold normalize
    exact Nat.le_trans (pushNorm_length_le op (normalize rest)) (Nat.succ_le_succ ih)

/-- Syntactic cascading reduction witness: `normalize` collapses
    `[CO, IN, IN, DE]` to `[]` in one pass (semantics preserved by `normalize_sound`
    under any `AlgebraicLaws` interpreter). -/
theorem normalize_cascading_example :
    normalize [HexadOp.CO, HexadOp.IN, HexadOp.IN, HexadOp.DE] = [] :=
  rfl

/-- Idempotent projection witness: `[P, P, P]` collapses to `[P]`. -/
theorem normalize_idempotent_persp_example :
    normalize [HexadOp.P, HexadOp.P, HexadOp.P] = [HexadOp.P] :=
  rfl

-------------------------------------------------------------------------------
-- 3. Canonical Hexad cycle
-------------------------------------------------------------------------------

/-- Canonical six-operator Hexad cycle in ratified family order `P, IN, CO, DE, RE, SY`. -/
def hexadCycle : Program :=
  [HexadOp.P, HexadOp.IN, HexadOp.CO, HexadOp.DE, HexadOp.RE, HexadOp.SY]

theorem hexadCycle_length : hexadCycle.length = 6 := rfl

theorem hexadCycle_covers_all (op : HexadOp) : op ∈ hexadCycle := by
  cases op with
  | P => exact List.Mem.head _
  | IN => exact List.Mem.tail _ (List.Mem.head _)
  | CO => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | DE => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | RE => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | SY => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

-------------------------------------------------------------------------------
-- 4. Concrete consistent model & non-commutativity / retraction witnesses
-------------------------------------------------------------------------------

/-- Concrete state-machine interpreter on `Bool × Nat` inhabiting `AlgebraicLaws`:
    `P` projects the flag to `true`, `IN` flips the flag, `CO` increments depth,
    `DE` decrements depth, and `RE`/`SY` preserve state. -/
def demoInterpreter : Interpreter (Bool × Nat) where
  step
    | HexadOp.P, (_, n) => (true, n)
    | HexadOp.IN, (b, n) => (!b, n)
    | HexadOp.CO, (b, n) => (b, n + 1)
    | HexadOp.DE, (b, n) => (b, n - 1)
    | HexadOp.RE, s => s
    | HexadOp.SY, s => s

/-- Consistency witness: `demoInterpreter` satisfies all three `AlgebraicLaws`. -/
theorem demoInterpreter_lawful : AlgebraicLaws demoInterpreter where
  inv_involutive := fun ⟨b, n⟩ => by
    cases b <;> rfl
  persp_idempotent := fun ⟨_, _⟩ => rfl
  de_after_co := fun ⟨_, _⟩ => rfl

/-- Non-commutativity witness at `(false, 0)` under `demoInterpreter`:
    `[P, IN]` and `[IN, P]` produce distinct states. -/
theorem demoInterpreter_P_IN_noncomm :
    evalProgram demoInterpreter [HexadOp.P, HexadOp.IN] (false, 0) ≠
    evalProgram demoInterpreter [HexadOp.IN, HexadOp.P] (false, 0) := by
  intro h
  exact Bool.noConfusion (congrArg Prod.fst h)

/-- One-sided section-retraction witness: although `DE ∘ CO = id`, `CO` after `DE`
    is not identity at `(false, 0)`. -/
theorem demoInterpreter_CO_DE_not_two_sided_inverse :
    evalProgram demoInterpreter [HexadOp.DE, HexadOp.CO] (false, 0) ≠ (false, 0) := by
  intro h
  exact Nat.noConfusion (congrArg Prod.snd h)

end HummblFormalization.TransformationAlgebra
