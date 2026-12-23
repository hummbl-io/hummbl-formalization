import HummblFormalization.Base120.BondingRules

/-!
# Base120 multi-step pipeline algebra and CompositionMatrix soundness

Extends `HummblFormalization.Base120.BondingRules` from single-step family-pair
predicates (`langOK`, `legacyOK`, `loopOK`, `defaultMatrix`) to arbitrary-length
pipelines (`List Family`), multi-step reachability (`Reachable`), the 5-strata
condensation DAG, and populated `hummbl-lattice` `CompositionMatrix` soundness.

## Primary sources

* `base120/base120lang/ast_nodes.py`: `FAMILY_COMPATIBILITY` (`base120#75`),
  `Chain`, and `is_compatible` over canonical order `P, IN, CO, DE, RE, SY`.
* `hummbl-lattice/hummbl_lattice/models.py`: `CompositionMatrix` 6×6 family-pair
  admissibility states (`undefined | admissible | inadmissible | deprecated`).
* `HummblFormalization/Base120/BondingRules.lean`: single-step relations
  `langOK`, `legacyOK`, `loopOK`, and `State` / `defaultMatrix`.

## Main results

1. **Chain algebra & boundaries**: `ValidChain` (with computable mirror
   `validChainBool_iff`), middle-junction composition (`validChain_append_middle`),
   backward compatibility of `base120#75` on all pipelines (`legacy_chain_valid_lang`),
   and boundary invariants (`lang_SY_only_last`, `lang_P_only_first`).
2. **5-strata condensation DAG**: collapsing `{CO, DE}` into a single stratum
   `Stratum.code` yields `P < IN < {CO, DE} < RE < SY`. `langOK` is characterized
   exactly as strict stratum increase plus the `CO ↔ DE` swap
   (`langOK_eq_strict_stratum_or_code_swap`), and the induced condensation graph
   is the complete strict order on 5 strata (`condensation_is_strict_order`).
3. **Reachability, cycle confinement, and horizon dichotomy**:
   `Reachable langOK` is characterized exactly (`lang_reachable_iff`). Every
   non-empty directed cycle in `langOK` — including all intermediate nodes — is
   confined to `{CO, DE}` (`lang_cycle_confined_to_code`,
   `lang_cycle_all_members_code`). Adding `CO → DE` in `base120#75` transitions
   valid chains from bounded length (`legacy_chain_length_le_6`) to unbounded
   length (`lang_unbounded_chains`), while strictly stratum-increasing chains
   have length `≤ 5` (`strict_stratum_chain_length_le_5`) and the cyclic Rule B
   loop is strongly connected (`loop_strongly_connected`).
4. **`CompositionMatrix` soundness & refinement**: any matrix `m` satisfying
   `SoundForLang m` inherits chain validity, `P`-initiality, `SY`-terminality,
   and `{CO, DE}` cycle confinement. Excluding either `CO → DE` or `DE → CO`
   (for example via deprecation) makes `m` strictly acyclic and bounds every
   `m`-valid chain to length `≤ 6` (`sound_matrix_acyclic_without_backedge`,
   `sound_matrix_length_le_6_without_backedge`).

## What this is NOT

* Not operator-level semantics inside the 20 models per family (e.g. P1–P20).
* Not runtime LLM execution semantics, budget enforcement, or conditional
  branching in `base120lang/interpreter.py`.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.Base120.PipelineAlgebra

open HummblFormalization.Base120.Bonding

-------------------------------------------------------------------------------
-- Section 1: Multi-step valid chains
-------------------------------------------------------------------------------

/-- A sequence of families is a valid chain under transition rule `r` when
    every adjacent pair `(a, b)` satisfies `r a b = true`. Empty and singleton
    chains have no transitions and are vacuously valid. -/
def ValidChain (r : Family → Family → Bool) : List Family → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => r a b = true ∧ ValidChain r (b :: rest)

/-- Computable Boolean checker mirroring `ValidChain`. -/
def validChainBool (r : Family → Family → Bool) : List Family → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => r a b && validChainBool r (b :: rest)

theorem validChainBool_iff (r : Family → Family → Bool) (xs : List Family) :
    validChainBool r xs = true ↔ ValidChain r xs := by
  match xs with
  | [] =>
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  | [_] =>
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  | a :: b :: rest =>
    have ih := validChainBool_iff r (b :: rest)
    dsimp only [validChainBool, ValidChain]
    cases hr : r a b with
    | false =>
      exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => Bool.noConfusion h⟩
    | true =>
      exact ⟨fun h => ⟨rfl, ih.mp h⟩, fun ⟨_, h⟩ => ih.mpr h⟩

/-- Monotonicity of `ValidChain` under transition-rule inclusion. -/
theorem validChain_subrule {r₁ r₂ : Family → Family → Bool}
    (hsub : ∀ a b, r₁ a b = true → r₂ a b = true)
    {xs : List Family} (h : ValidChain r₁ xs) : ValidChain r₂ xs := by
  match xs with
  | [] => trivial
  | [_] => trivial
  | a :: b :: rest =>
    exact ⟨hsub a b h.1, validChain_subrule hsub h.2⟩

theorem legacyOK_implies_langOK (a b : Family) (h : legacyOK a b = true) :
    langOK a b = true := by
  revert h
  cases a <;> cases b <;> decide

/-- Backward compatibility of `base120#75`: every pre-#75 valid chain remains
    valid under `langOK`. -/
theorem legacy_chain_valid_lang {xs : List Family} (h : ValidChain legacyOK xs) :
    ValidChain langOK xs :=
  validChain_subrule legacyOK_implies_langOK h

/-- Two valid chains sharing a junction family `a` (with `xs` and `ys` possibly
    empty) compose into a valid chain, and conversely any split of a valid
    chain at an element `a` yields two valid chains meeting at `a`. -/
theorem validChain_append_middle (r : Family → Family → Bool)
    (xs ys : List Family) (a : Family) :
    ValidChain r (xs ++ a :: ys) ↔ ValidChain r (xs ++ [a]) ∧ ValidChain r (a :: ys) := by
  match xs with
  | [] =>
    simp only [List.nil_append, ValidChain]
    exact ⟨fun h => ⟨trivial, h⟩, fun ⟨_, h⟩ => h⟩
  | [x] =>
    simp only [List.cons_append, List.nil_append, ValidChain]
    exact ⟨fun ⟨hxa, hys⟩ => ⟨⟨hxa, trivial⟩, hys⟩, fun ⟨⟨hxa, _⟩, hys⟩ => ⟨hxa, hys⟩⟩
  | x :: y :: rest =>
    have ih := validChain_append_middle r (y :: rest) ys a
    simp only [List.cons_append, ValidChain] at ih ⊢
    exact ⟨fun ⟨hxy, htail⟩ =>
        let ⟨hl, hr⟩ := ih.mp htail
        ⟨⟨hxy, hl⟩, hr⟩,
      fun ⟨⟨hxy, hl⟩, hr⟩ =>
        ⟨hxy, ih.mpr ⟨hl, hr⟩⟩⟩

theorem validChain_of_append_right {r : Family → Family → Bool}
    {xs ys : List Family} (h : ValidChain r (xs ++ ys)) : ValidChain r ys := by
  match xs with
  | [] => exact h
  | x :: rest =>
    cases rest with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b tl => exact h.2
    | cons y rest' =>
      exact validChain_of_append_right (xs := y :: rest') h.2

theorem validChain_of_append_left {r : Family → Family → Bool}
    {xs ys : List Family} (h : ValidChain r (xs ++ ys)) : ValidChain r xs := by
  match xs with
  | [] => trivial
  | [_] => trivial
  | x :: y :: rest =>
    exact ⟨h.1, validChain_of_append_left (xs := y :: rest) h.2⟩

/-- In any valid `langOK` chain, `SY` can appear only as the final element. -/
theorem lang_SY_only_last (xs rest : List Family)
    (h : ValidChain langOK (xs ++ .SY :: rest)) : rest = [] := by
  have hsuf : ValidChain langOK (.SY :: rest) := validChain_of_append_right h
  cases rest with
  | nil => rfl
  | cons b tl =>
    have hbad : langOK .SY b = true := hsuf.1
    rw [langOK_SY_terminal b] at hbad
    cases hbad

/-- In any valid `langOK` chain, `P` can never appear after the first element. -/
theorem lang_P_only_first (a : Family) (xs : List Family)
    (h : ValidChain langOK (a :: xs)) : .P ∉ xs := by
  match xs with
  | [] =>
    intro hmem
    cases hmem
  | b :: rest =>
    intro hmem
    cases hmem with
    | head =>
      have hbad : langOK a .P = true := h.1
      rw [langOK_P_initial a] at hbad
      cases hbad
    | tail _ hrest =>
      exact lang_P_only_first b rest h.2 hrest

-------------------------------------------------------------------------------
-- Section 2: 5-strata condensation DAG (P < IN < {CO, DE} < RE < SY)
-------------------------------------------------------------------------------

/-- Five-stratum quotient of `Family` obtained by collapsing the unique
    `CO ↔ DE` two-cycle into `code`. -/
inductive Stratum where
  | perspective
  | inversion
  | code
  | recursion
  | synthesis
  deriving DecidableEq, Repr

namespace Stratum

def level : Stratum → Nat
  | .perspective => 0
  | .inversion   => 1
  | .code        => 2
  | .recursion   => 3
  | .synthesis   => 4

/-- Canonical representative family for each stratum. -/
def rep : Stratum → Family
  | .perspective => .P
  | .inversion   => .IN
  | .code        => .CO
  | .recursion   => .RE
  | .synthesis   => .SY

theorem level_le_four (s : Stratum) : s.level ≤ 4 := by
  cases s <;> decide

theorem level_inj {s₁ s₂ : Stratum} (h : s₁.level = s₂.level) : s₁ = s₂ := by
  revert h
  cases s₁ <;> cases s₂ <;> decide

end Stratum

/-- Quotient projection from families to the 5 condensation strata. -/
def stratumOf : Family → Stratum
  | .P  => .perspective
  | .IN => .inversion
  | .CO => .code
  | .DE => .code
  | .RE => .recursion
  | .SY => .synthesis

theorem stratumOf_rep (s : Stratum) : stratumOf s.rep = s := by
  cases s <;> rfl

theorem stratumOf_eq_code_iff (a : Family) :
    stratumOf a = .code ↔ a = .CO ∨ a = .DE := by
  cases a <;> decide

/-- Exact algebraic characterization of `langOK`: strict stratum progression
    or the bidirectional `CO ↔ DE` swap. -/
theorem langOK_eq_strict_stratum_or_code_swap (a b : Family) :
    langOK a b = true ↔
      (stratumOf a).level < (stratumOf b).level ∨
      ((a = .CO ∧ b = .DE) ∨ (a = .DE ∧ b = .CO)) := by
  cases a <;> cases b <;> decide

/-- Every `langOK` transition is non-decreasing in stratum level. -/
theorem langOK_stratum_mono (a b : Family) (h : langOK a b = true) :
    (stratumOf a).level ≤ (stratumOf b).level := by
  revert h
  cases a <;> cases b <;> decide

/-- A `langOK` transition stays in the same stratum iff it swaps `CO` and `DE`. -/
theorem langOK_same_stratum_iff (a b : Family) (h : langOK a b = true) :
    stratumOf a = stratumOf b ↔ (a = .CO ∧ b = .DE) ∨ (a = .DE ∧ b = .CO) := by
  revert h
  cases a <;> cases b <;> decide

/-- Cross-stratum edge induced by `langOK` on the 5-stratum quotient. -/
def stratumEdge (s₁ s₂ : Stratum) : Prop :=
  ∃ a b : Family,
    stratumOf a = s₁ ∧ stratumOf b = s₂ ∧ langOK a b = true ∧ s₁ ≠ s₂

/-- The condensation graph of `langOK` on `Stratum` is the complete strict
    total order `perspective < inversion < code < recursion < synthesis`. -/
theorem condensation_is_strict_order (s₁ s₂ : Stratum) :
    stratumEdge s₁ s₂ ↔ s₁.level < s₂.level := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hne⟩
    have hle : (stratumOf a).level ≤ (stratumOf b).level := langOK_stratum_mono a b hab
    rw [ha, hb] at hle
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (hne (Stratum.level_inj heq))
  · intro hlt
    refine ⟨s₁.rep, s₂.rep, stratumOf_rep s₁, stratumOf_rep s₂, ?_, ?_⟩
    · exact (langOK_eq_strict_stratum_or_code_swap s₁.rep s₂.rep).mpr
        (Or.inl (by rw [stratumOf_rep, stratumOf_rep]; exact hlt))
    · intro heq
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt

/-- Stratum levels are non-decreasing along any valid `langOK` chain. -/
theorem lang_chain_stratum_mono (a : Family) (xs : List Family)
    (h : ValidChain langOK (a :: xs)) :
    ∀ b ∈ xs, (stratumOf a).level ≤ (stratumOf b).level := by
  match xs with
  | [] =>
    intro _ hmem
    cases hmem
  | c :: rest =>
    intro b hmem
    have hac : (stratumOf a).level ≤ (stratumOf c).level := langOK_stratum_mono a c h.1
    cases hmem with
    | head => exact hac
    | tail _ hrest =>
      exact Nat.le_trans hac (lang_chain_stratum_mono c rest h.2 b hrest)

-------------------------------------------------------------------------------
-- Section 3: Multi-step reachability, cycle confinement, and length dichotomy
-------------------------------------------------------------------------------

/-- Non-empty multi-step reachability (transitive closure `r⁺`). -/
inductive Reachable (r : Family → Family → Bool) : Family → Family → Prop where
  | single {a b : Family} : r a b = true → Reachable r a b
  | step {a b c : Family} : r a b = true → Reachable r b c → Reachable r a c

theorem Reachable.trans {r : Family → Family → Bool} {a b c : Family}
    (h₁ : Reachable r a b) (h₂ : Reachable r b c) : Reachable r a c := by
  induction h₁ with
  | single hab => exact Reachable.step hab h₂
  | step hab _ ih => exact Reachable.step hab (ih h₂)

theorem Reachable.subrule {r₁ r₂ : Family → Family → Bool}
    (hsub : ∀ a b, r₁ a b = true → r₂ a b = true)
    {a b : Family} (h : Reachable r₁ a b) : Reachable r₂ a b := by
  induction h with
  | single hab => exact Reachable.single (hsub _ _ hab)
  | step hab _ ih => exact Reachable.step (hsub _ _ hab) ih

/-- Non-empty reachability coincides with the existence of a valid chain
    starting at `a` and ending at `b` with at least one transition. -/
theorem reachable_iff_validChain (r : Family → Family → Bool) (a b : Family) :
    Reachable r a b ↔ ∃ mid : List Family, ValidChain r (a :: mid ++ [b]) := by
  constructor
  · intro h
    induction h with
    | single hab => exact ⟨[], ⟨hab, trivial⟩⟩
    | step hab _ ih =>
      obtain ⟨mid, hmid⟩ := ih
      exact ⟨_ :: mid, ⟨hab, hmid⟩⟩
  · rintro ⟨mid, h⟩
    induction mid generalizing a with
    | nil => exact Reachable.single h.1
    | cons c rest ih => exact Reachable.step h.1 (ih c h.2)

theorem lang_reachable_stratum_le {a b : Family} (h : Reachable langOK a b) :
    (stratumOf a).level ≤ (stratumOf b).level := by
  induction h with
  | single hab => exact langOK_stratum_mono _ _ hab
  | step hab _ ih => exact Nat.le_trans (langOK_stratum_mono _ _ hab) ih

/-- Exact closed-form characterization of `Reachable langOK`: either `b` lies
    in a strictly higher stratum than `a`, or both lie in `{CO, DE}`. -/
theorem lang_reachable_iff (a b : Family) :
    Reachable langOK a b ↔
      (stratumOf a).level < (stratumOf b).level ∨
      (stratumOf a = .code ∧ stratumOf b = .code) := by
  constructor
  · intro h
    induction h with
    | single hab =>
      rcases (langOK_eq_strict_stratum_or_code_swap _ _).mp hab with hlt | hswap
      · exact Or.inl hlt
      · rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inr ⟨rfl, rfl⟩
    | @step x y z hab hbc ih =>
      rcases (langOK_eq_strict_stratum_or_code_swap x y).mp hab with hlt | hswap
      · exact Or.inl (Nat.lt_of_lt_of_le hlt (lang_reachable_stratum_le hbc))
      · have hcode_eq : stratumOf x = stratumOf y := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        rcases ih with hlt2 | ⟨h1, h2⟩
        · exact Or.inl (by rw [hcode_eq]; exact hlt2)
        · exact Or.inr ⟨by rw [hcode_eq]; exact h1, h2⟩
  · rintro (hlt | ⟨ha, hb⟩)
    · exact Reachable.single
        ((langOK_eq_strict_stratum_or_code_swap a b).mpr (Or.inl hlt))
    · have ha' : a = .CO ∨ a = .DE := (stratumOf_eq_code_iff a).mp ha
      have hb' : b = .CO ∨ b = .DE := (stratumOf_eq_code_iff b).mp hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact Reachable.step (by decide : langOK .CO .DE = true)
          (Reachable.single (by decide : langOK .DE .CO = true))
      · exact Reachable.single (by decide : langOK .CO .DE = true)
      · exact Reachable.single (by decide : langOK .DE .CO = true)
      · exact Reachable.step (by decide : langOK .DE .CO = true)
          (Reachable.single (by decide : langOK .CO .DE = true))

/-- Cycle confinement: a family lies on a non-empty directed cycle in `langOK`
    if and only if it is `CO` or `DE`. -/
theorem lang_cycle_confined_to_code (a : Family) :
    Reachable langOK a a ↔ (a = .CO ∨ a = .DE) := by
  constructor
  · intro h
    rcases (lang_reachable_iff a a).mp h with hlt | ⟨hcode, _⟩
    · exact False.elim (Nat.lt_irrefl _ hlt)
    · exact (stratumOf_eq_code_iff a).mp hcode
  · intro h
    have hcode : stratumOf a = .code := (stratumOf_eq_code_iff a).mpr h
    exact (lang_reachable_iff a a).mpr (Or.inr ⟨hcode, hcode⟩)

-- Local constructive list helpers: avoid Init's `List.append_of_mem` and
-- `List.append_assoc`, which depend on `propext`, keeping all 52 public
-- theorems strictly zero-axiom (`[]`).
private theorem list_mem_split {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre post : List α, xs = pre ++ x :: post := by
  induction h with
  | head => exact ⟨[], _, rfl⟩
  | tail y _ ih =>
    obtain ⟨pre, post, rfl⟩ := ih
    exact ⟨y :: pre, post, rfl⟩

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => exact congrArg (List.cons a) ih

/-- Full-chain cycle confinement: every node (start and all intermediate
    elements) on any non-empty closed valid `langOK` chain
    `a :: mid ++ [a]` (length ≥ 2) belongs to `{CO, DE}`. -/
theorem lang_cycle_all_members_code (a : Family) (mid : List Family)
    (h : ValidChain langOK (a :: mid ++ [a])) :
    ∀ x ∈ a :: mid, x = .CO ∨ x = .DE := by
  intro x hmem
  cases hmem with
  | head =>
    have hcyc : Reachable langOK a a := (reachable_iff_validChain langOK a a).mpr ⟨mid, h⟩
    exact (lang_cycle_confined_to_code a).mp hcyc
  | tail _ hmid =>
    obtain ⟨pre, post, hsplit⟩ := list_mem_split hmid
    rw [hsplit] at h
    have hrew : a :: (pre ++ x :: post) ++ [a] = (a :: pre) ++ x :: (post ++ [a]) :=
      congrArg (List.cons a) (list_append_assoc pre (x :: post) [a])
    rw [hrew] at h
    have ⟨hleft, hright⟩ := (validChain_append_middle langOK (a :: pre) (post ++ [a]) x).mp h
    have hax : Reachable langOK a x :=
      (reachable_iff_validChain langOK a x).mpr ⟨pre, hleft⟩
    have hxa : Reachable langOK x a :=
      (reachable_iff_validChain langOK x a).mpr ⟨post, hright⟩
    exact (lang_cycle_confined_to_code x).mp (hxa.trans hax)

-- Length dichotomy: legacyOK (pre-#75) is bounded by 6; langOK is unbounded.

theorem legacyRank_le_five (a : Family) : a.legacyRank ≤ 5 := by
  cases a <;> decide

theorem rank_le_five (a : Family) : a.rank ≤ 5 := by
  cases a <;> decide

theorem legacy_reachable_lt {a b : Family} (h : Reachable legacyOK a b) :
    a.legacyRank < b.legacyRank := by
  induction h with
  | single hab => exact of_decide_eq_true hab
  | step hab _ ih => exact Nat.lt_trans (of_decide_eq_true hab) ih

theorem legacy_acyclic (a : Family) : ¬ Reachable legacyOK a a :=
  fun h => Nat.lt_irrefl _ (legacy_reachable_lt h)

private theorem legacy_chain_rank_bound (a : Family) (xs : List Family)
    (h : ValidChain legacyOK (a :: xs)) : a.legacyRank + xs.length ≤ 5 := by
  match xs with
  | [] => exact legacyRank_le_five a
  | b :: rest =>
    have hlt : a.legacyRank < b.legacyRank := of_decide_eq_true h.1
    have ih : b.legacyRank + rest.length ≤ 5 := legacy_chain_rank_bound b rest h.2
    have hstep : a.legacyRank + (rest.length + 1) ≤ b.legacyRank + rest.length := by
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.add_le_add_right hlt rest.length
    exact Nat.le_trans hstep ih

/-- Every pre-`base120#75` valid chain has length at most 6, since
    `Bonding.legacyOK` enforces strict increase of `Family.legacyRank`
    (`0..5`) on every step. -/
theorem legacy_chain_length_le_6 (xs : List Family)
    (h : ValidChain legacyOK xs) : xs.length ≤ 6 := by
  cases xs with
  | nil => exact Nat.zero_le 6
  | cons a rest =>
    have hb : a.legacyRank + rest.length ≤ 5 := legacy_chain_rank_bound a rest h
    have hrest : rest.length ≤ 5 := Nat.le_trans (Nat.le_add_left rest.length a.legacyRank) hb
    exact Nat.succ_le_succ hrest

/-- Alternating `CO ↔ DE` chain of arbitrary length `n`. -/
def codeAlternation : Nat → Family → List Family
  | 0, _ => []
  | n + 1, a => a :: codeAlternation n (if a == .CO then .DE else .CO)

theorem codeAlternation_length (n : Nat) (a : Family) :
    (codeAlternation n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    dsimp only [codeAlternation, List.length]
    exact congrArg Nat.succ (ih _)

theorem codeAlternation_valid (n : Nat) (a : Family) (ha : a = .CO ∨ a = .DE) :
    ValidChain langOK (codeAlternation n a) := by
  induction n generalizing a with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => trivial
    | succ m =>
      rcases ha with rfl | rfl
      · exact ⟨by decide, ih .DE (Or.inr rfl)⟩
      · exact ⟨by decide, ih .CO (Or.inl rfl)⟩

/-- Adding `CO → DE` in `base120#75` yields valid `langOK` chains of arbitrary
    finite length (constructed via `codeAlternation`; conversely,
    `sound_matrix_length_le_6_without_backedge` shows removing either
    direction of `CO ↔ DE` restores the `≤ 6` length bound). -/
theorem lang_unbounded_chains (n : Nat) :
    ∃ xs : List Family, xs.length = n ∧ ValidChain langOK xs :=
  ⟨codeAlternation n .CO, codeAlternation_length n .CO,
    codeAlternation_valid n .CO (Or.inl rfl)⟩

/-- Strict cross-stratum transition rule (excluding `CO ↔ DE` oscillation). -/
def strictStratumOK (a b : Family) : Bool :=
  decide ((stratumOf a).level < (stratumOf b).level)

private theorem strict_stratum_chain_bound (a : Family) (xs : List Family)
    (h : ValidChain strictStratumOK (a :: xs)) :
    (stratumOf a).level + xs.length ≤ 4 := by
  match xs with
  | [] => exact Stratum.level_le_four (stratumOf a)
  | b :: rest =>
    have hlt : (stratumOf a).level < (stratumOf b).level := of_decide_eq_true h.1
    have ih : (stratumOf b).level + rest.length ≤ 4 := strict_stratum_chain_bound b rest h.2
    have hstep : (stratumOf a).level + (rest.length + 1) ≤ (stratumOf b).level + rest.length := by
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.add_le_add_right hlt rest.length
    exact Nat.le_trans hstep ih

/-- Any chain that strictly advances strata at every step has length at most 5. -/
theorem strict_stratum_chain_length_le_5 (xs : List Family)
    (h : ValidChain strictStratumOK xs) : xs.length ≤ 5 := by
  cases xs with
  | nil => exact Nat.zero_le 5
  | cons a rest =>
    have hb : (stratumOf a).level + rest.length ≤ 4 := strict_stratum_chain_bound a rest h
    have hrest : rest.length ≤ 4 := Nat.le_trans (Nat.le_add_left rest.length (stratumOf a).level) hb
    exact Nat.succ_le_succ hrest

private theorem loopOK_next (a : Family) : loopOK a a.next = true := by
  cases a <;> decide

private theorem loop_reach_step {a b : Family} (h : Reachable loopOK a.next b) :
    Reachable loopOK a b :=
  Reachable.step (loopOK_next a) h

private theorem loop_reach_one (a : Family) : Reachable loopOK a a.next :=
  Reachable.single (loopOK_next a)

/-- Contrast with Rule B: the canonical 6-agent loop is strongly connected
    (every family reaches every family, including itself). -/
theorem loop_strongly_connected (a b : Family) : Reachable loopOK a b := by
  have r1 : ∀ x : Family, Reachable loopOK x x.next := loop_reach_one
  have r2 : ∀ x : Family, Reachable loopOK x x.next.next :=
    fun x => loop_reach_step (r1 x.next)
  have r3 : ∀ x : Family, Reachable loopOK x x.next.next.next :=
    fun x => loop_reach_step (r2 x.next)
  have r4 : ∀ x : Family, Reachable loopOK x x.next.next.next.next :=
    fun x => loop_reach_step (r3 x.next)
  have r5 : ∀ x : Family, Reachable loopOK x x.next.next.next.next.next :=
    fun x => loop_reach_step (r4 x.next)
  have r6 : ∀ x : Family, Reachable loopOK x x.next.next.next.next.next.next :=
    fun x => loop_reach_step (r5 x.next)
  cases a <;> cases b
  · exact r6 .P
  · exact r1 .P
  · exact r2 .P
  · exact r3 .P
  · exact r4 .P
  · exact r5 .P
  · exact r5 .IN
  · exact r6 .IN
  · exact r1 .IN
  · exact r2 .IN
  · exact r3 .IN
  · exact r4 .IN
  · exact r4 .CO
  · exact r5 .CO
  · exact r6 .CO
  · exact r1 .CO
  · exact r2 .CO
  · exact r3 .CO
  · exact r3 .DE
  · exact r4 .DE
  · exact r5 .DE
  · exact r6 .DE
  · exact r1 .DE
  · exact r2 .DE
  · exact r2 .RE
  · exact r3 .RE
  · exact r4 .RE
  · exact r5 .RE
  · exact r6 .RE
  · exact r1 .RE
  · exact r1 .SY
  · exact r2 .SY
  · exact r3 .SY
  · exact r4 .SY
  · exact r5 .SY
  · exact r6 .SY

-------------------------------------------------------------------------------
-- Section 4: Populated CompositionMatrix soundness and refinement (Rule C)
-------------------------------------------------------------------------------

/-- A 6×6 family-pair composition admissibility matrix (`hummbl-lattice`). -/
abbrev CompMatrix := Family → Family → State

/-- Boolean transition relation induced by a `CompositionMatrix`: only
    explicitly `admissible` cells permit a step. -/
def matrixOK (m : CompMatrix) (a b : Family) : Bool :=
  m a b == .admissible

/-- A `CompositionMatrix` is sound for `base120lang` when every cell it marks
    `admissible` is permitted by `langOK`. -/
def SoundForLang (m : CompMatrix) : Prop :=
  ∀ a b : Family, m a b = .admissible → langOK a b = true

/-- Matrix refinement: `m₁` refines `m₂` when every transition admitted by
    `m₁` is also admitted by `m₂`. -/
def Refines (m₁ m₂ : CompMatrix) : Prop :=
  ∀ a b : Family, matrixOK m₁ a b = true → matrixOK m₂ a b = true

/-- Canonical `CompositionMatrix` realizing `langOK` exactly. -/
def langMatrix (a b : Family) : State :=
  if langOK a b then .admissible else .inadmissible

/-- Pointwise update of one cell `(x, y)` in a `CompositionMatrix`. -/
def updateCell (m : CompMatrix) (x y : Family) (s : State) (a b : Family) : State :=
  if a == x && b == y then s else m a b

theorem matrixOK_eq_true_iff (m : CompMatrix) (a b : Family) :
    matrixOK m a b = true ↔ m a b = .admissible := by
  dsimp only [matrixOK]
  cases m a b with
  | admissible => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | undefined => exact ⟨fun hc => Bool.noConfusion hc, fun hc => State.noConfusion hc⟩
  | inadmissible => exact ⟨fun hc => Bool.noConfusion hc, fun hc => State.noConfusion hc⟩
  | deprecated => exact ⟨fun hc => Bool.noConfusion hc, fun hc => State.noConfusion hc⟩

theorem defaultMatrix_sound : SoundForLang defaultMatrix := by
  intro a b h
  cases h

theorem defaultMatrix_no_step (a b : Family) (rest : List Family) :
    ¬ ValidChain (matrixOK defaultMatrix) (a :: b :: rest) := by
  intro h
  cases h.1

theorem langMatrix_exact (a b : Family) : matrixOK langMatrix a b = langOK a b := by
  cases a <;> cases b <;> decide

theorem langMatrix_sound : SoundForLang langMatrix := by
  intro a b h
  have hm : matrixOK langMatrix a b = true := (matrixOK_eq_true_iff langMatrix a b).mpr h
  rw [langMatrix_exact] at hm
  exact hm

theorem langMatrix_admits_16 : (pairsWhere (matrixOK langMatrix)).length = 16 := by
  decide

/-- Every chain valid under a `SoundForLang` matrix is valid under `langOK`
    (non-`admissible` cells — `undefined`, `inadmissible`, `deprecated` — are
    disallowed by `matrixOK` and cannot appear in a valid matrix chain). -/
theorem sound_matrix_validChain {m : CompMatrix} (hm : SoundForLang m)
    {xs : List Family} (h : ValidChain (matrixOK m) xs) : ValidChain langOK xs :=
  validChain_subrule (fun a b hab => hm a b ((matrixOK_eq_true_iff m a b).mp hab)) h

theorem sound_matrix_SY_only_last {m : CompMatrix} (hm : SoundForLang m)
    (xs rest : List Family) (h : ValidChain (matrixOK m) (xs ++ .SY :: rest)) :
    rest = [] :=
  lang_SY_only_last xs rest (sound_matrix_validChain hm h)

theorem sound_matrix_P_only_first {m : CompMatrix} (hm : SoundForLang m)
    (a : Family) (xs : List Family) (h : ValidChain (matrixOK m) (a :: xs)) :
    .P ∉ xs :=
  lang_P_only_first a xs (sound_matrix_validChain hm h)

theorem sound_matrix_cycle_confined {m : CompMatrix} (hm : SoundForLang m)
    {a : Family} (h : Reachable (matrixOK m) a a) : a = .CO ∨ a = .DE :=
  (lang_cycle_confined_to_code a).mp
    (h.subrule (fun x y hxy => hm x y ((matrixOK_eq_true_iff m x y).mp hxy)))

private theorem langOK_without_co_de_implies_legacy (a b : Family)
    (h : langOK a b = true) (hne : ¬ (a = .CO ∧ b = .DE)) : legacyOK a b = true := by
  revert h hne
  cases a <;> cases b <;> decide

private theorem langOK_without_de_co_implies_rank (a b : Family)
    (h : langOK a b = true) (hne : ¬ (a = .DE ∧ b = .CO)) : a.rank < b.rank := by
  revert h hne
  cases a <;> cases b <;> decide

private theorem sound_matrix_no_co_de_implies_legacy {m : CompMatrix}
    (hm : SoundForLang m) (hno : m .CO .DE ≠ .admissible) (a b : Family)
    (hab : matrixOK m a b = true) : legacyOK a b = true := by
  have hmab : m a b = .admissible := (matrixOK_eq_true_iff m a b).mp hab
  refine langOK_without_co_de_implies_legacy a b (hm a b hmab) ?_
  rintro ⟨rfl, rfl⟩
  exact hno hmab

private theorem sound_matrix_no_de_co_implies_rank {m : CompMatrix}
    (hm : SoundForLang m) (hno : m .DE .CO ≠ .admissible) (a b : Family)
    (hab : matrixOK m a b = true) : a.rank < b.rank := by
  have hmab : m a b = .admissible := (matrixOK_eq_true_iff m a b).mp hab
  refine langOK_without_de_co_implies_rank a b (hm a b hmab) ?_
  rintro ⟨rfl, rfl⟩
  exact hno hmab

private theorem rank_chain_bound {r : Family → Family → Bool}
    (hinc : ∀ a b, r a b = true → a.rank < b.rank)
    (a : Family) (xs : List Family) (h : ValidChain r (a :: xs)) :
    a.rank + xs.length ≤ 5 := by
  match xs with
  | [] => exact rank_le_five a
  | b :: rest =>
    have hlt : a.rank < b.rank := hinc a b h.1
    have ih : b.rank + rest.length ≤ 5 := rank_chain_bound hinc b rest h.2
    have hstep : a.rank + (rest.length + 1) ≤ b.rank + rest.length := by
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.add_le_add_right hlt rest.length
    exact Nat.le_trans hstep ih

private theorem rank_reachable_lt {r : Family → Family → Bool}
    (hinc : ∀ a b, r a b = true → a.rank < b.rank)
    {a b : Family} (h : Reachable r a b) : a.rank < b.rank := by
  induction h with
  | single hab => exact hinc _ _ hab
  | step hab _ ih => exact Nat.lt_trans (hinc _ _ hab) ih

/-- Excluding either `CO → DE` or `DE → CO` from any sound `CompositionMatrix`
    eliminates all directed cycles. -/
theorem sound_matrix_acyclic_without_backedge {m : CompMatrix}
    (hm : SoundForLang m)
    (hno : m .CO .DE ≠ .admissible ∨ m .DE .CO ≠ .admissible)
    (a : Family) : ¬ Reachable (matrixOK m) a a := by
  intro hcyc
  rcases hno with hco | hde
  · exact legacy_acyclic a
      (hcyc.subrule (sound_matrix_no_co_de_implies_legacy hm hco))
  · exact Nat.lt_irrefl a.rank
      (rank_reachable_lt (sound_matrix_no_de_co_implies_rank hm hde) hcyc)

/-- Excluding either `CO → DE` or `DE → CO` from any sound `CompositionMatrix`
    bounds every valid chain to length at most 6. -/
theorem sound_matrix_length_le_6_without_backedge {m : CompMatrix}
    (hm : SoundForLang m)
    (hno : m .CO .DE ≠ .admissible ∨ m .DE .CO ≠ .admissible)
    (xs : List Family) (h : ValidChain (matrixOK m) xs) : xs.length ≤ 6 := by
  rcases hno with hco | hde
  · exact legacy_chain_length_le_6 xs
      (validChain_subrule (sound_matrix_no_co_de_implies_legacy hm hco) h)
  · cases xs with
    | nil => exact Nat.zero_le 6
    | cons a rest =>
      have hb : a.rank + rest.length ≤ 5 :=
        rank_chain_bound (sound_matrix_no_de_co_implies_rank hm hde) a rest h
      have hrest : rest.length ≤ 5 := Nat.le_trans (Nat.le_add_left rest.length a.rank) hb
      exact Nat.succ_le_succ hrest

theorem refines_refl (m : CompMatrix) : Refines m m :=
  fun _ _ h => h

theorem refines_trans {m₁ m₂ m₃ : CompMatrix}
    (h₁₂ : Refines m₁ m₂) (h₂₃ : Refines m₂ m₃) : Refines m₁ m₃ :=
  fun a b h => h₂₃ a b (h₁₂ a b h)

theorem refines_validChain {m₁ m₂ : CompMatrix} (hr : Refines m₁ m₂)
    {xs : List Family} (h : ValidChain (matrixOK m₁) xs) :
    ValidChain (matrixOK m₂) xs :=
  validChain_subrule hr h

/-- Updating any cell to a non-`admissible` state (`undefined`, `inadmissible`,
    or `deprecated`) refines the matrix. -/
theorem updateCell_non_admissible_refines (m : CompMatrix) (x y : Family)
    (s : State) (hs : s ≠ .admissible) :
    Refines (updateCell m x y s) m := by
  intro a b h
  have h' : updateCell m x y s a b = .admissible :=
    (matrixOK_eq_true_iff _ a b).mp h
  unfold updateCell at h'
  split at h'
  · exact False.elim (hs h')
  · exact (matrixOK_eq_true_iff m a b).mpr h'

/-- Deprecating a cell in a sound `CompositionMatrix` preserves soundness and
    strictly disables that transition. -/
theorem deprecate_preserves_soundness {m : CompMatrix} (hm : SoundForLang m)
    (x y : Family) :
    SoundForLang (updateCell m x y .deprecated) ∧
    matrixOK (updateCell m x y .deprecated) x y = false := by
  constructor
  · intro a b hab
    have href : Refines (updateCell m x y .deprecated) m :=
      updateCell_non_admissible_refines m x y .deprecated (by decide)
    have hok : matrixOK m a b = true :=
      href a b ((matrixOK_eq_true_iff _ a b).mpr hab)
    exact hm a b ((matrixOK_eq_true_iff m a b).mp hok)
  · dsimp only [matrixOK, updateCell]
    cases x <;> cases y <;> rfl

end HummblFormalization.Base120.PipelineAlgebra
