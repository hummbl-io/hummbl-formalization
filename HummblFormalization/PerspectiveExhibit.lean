import Init

/-!
# Perspective exhibit — observation frames, blindspots, refinement, and boundary objects

Deepening exhibit for the Base120 **P** (Perspective) family. Formalizes
observation frames (`Frame S O := S → O`), observational indistinguishability,
blindspots, the frame refinement preorder, product-frame perspective
composition, boundary-object invariant transport, a constructive finite
pigeonhole obstruction against lossless compression, and a concrete
multi-perspective disambiguation witness.

## Main results

1. **Observational equivalence & blindspots**: `Indistinguishable f` is an
   equivalence relation (`indistinguishable_refl`, `indistinguishable_symm`,
   `indistinguishable_trans`); injectivity implies absence of blindspots over
   arbitrary types (`blindspotFree_of_injective`), and the converse holds
   constructively under `[DecidableEq S]` (`injective_of_blindspotFree`).
2. **Frame refinement & information-loss monotonicity**: `Refines` is a
   preorder (`refines_refl`, `refines_trans`); factoring implies refinement
   (`refines_of_factorsThrough`); coarsening never eliminates a blindspot
   (`blindspot_propagates`, `blindspot_of_reframe`); any frame with a blindspot
   admits no exact recovery left inverse (`no_left_inverse_of_blindspot`).
3. **Perspective composition (product frames)**: `prodFrame f g` is the exact
   meet in the refinement preorder (`refines_prod_iff`), and a pair is a
   blindspot of `prodFrame f g` iff it is a blindspot of both `f` and `g`
   (`blindspot_prod_iff`).
4. **Frame-respecting properties & boundary objects**: well-defined predicates
   propagate to finer frames (`respectsFrame_of_refines`), fail when a
   blindspot splits truth values (`not_respectsFrame_of_blindspot_split`), and
   any `BoundaryObject` induces a shared invariant simultaneously well-defined
   under both frames (`boundaryObject_shared_invariant`,
   `boundaryObject_agrees_on_both`).
5. **Constructive finite pigeonhole obstruction**: every compressing frame
   `f : Frame (Fin (n + 1)) (Fin n)` has a blindspot (`pigeonhole_blindspot`)
   and cannot be injective (`no_injective_compressing_frame`), proved by direct
   induction without Mathlib or classical axioms.
6. **Multi-perspective disambiguation & boundary-object exhibits**:
   * `fstFrame` and `sndFrame` on `Bool × Bool` each have blindspots, yet their
     product frame is injective and blindspot-free
     (`multi_perspective_disambiguation`).
   * `leftView` and `rightView` on `Nat × Nat × Nat` share their middle
     coordinate through `sharedMidBoundary`, making middle-coordinate predicates
     well-defined in both frames while left-only predicates are not respected by
     `rightView` (`fstProp_not_respects_rightView`).

## What this is NOT

* Not the full Base120 P1–P20 cognitive heuristic catalog or a `World → World`
  algebra.
* Not empirical stakeholder mapping, human psychology, or probability/Bayesian
  belief updating over frames.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.PerspectiveExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helpers
-------------------------------------------------------------------------------

private theorem nat_lt_or_eq_or_gt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inr (Or.inl rfl)
    | succ b' => exact Or.inl (Nat.zero_lt_succ b')
  | succ a' ih =>
    cases b with
    | zero => exact Or.inr (Or.inr (Nat.zero_lt_succ a'))
    | succ b' =>
      cases ih b' with
      | inl h => exact Or.inl (Nat.succ_lt_succ h)
      | inr h =>
        cases h with
        | inl heq => exact Or.inr (Or.inl (congrArg Nat.succ heq))
        | inr hgt => exact Or.inr (Or.inr (Nat.succ_lt_succ hgt))

private theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

private theorem nat_sub_one_lt {a n : Nat} (hpos : 0 < a) (hlt : a < n + 1) : a - 1 < n := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 hpos)
  | succ a' => exact Nat.lt_of_succ_lt_succ hlt

private theorem nat_eq_of_sub_one_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (heq : a - 1 = b - 1) : a = b := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ a' =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hb)
    | succ b' => exact congrArg Nat.succ heq

private theorem nat_lt_of_lt_of_lt_sub_one {a v b : Nat} (hav : a < v) (hvb : v < b) :
    a < b - 1 := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero v hvb)
  | succ b' =>
    have hvle : v ≤ b' := Nat.le_of_lt_succ hvb
    exact Nat.lt_of_lt_of_le hav hvle

-------------------------------------------------------------------------------
-- 1. Observation frames, indistinguishability, and blindspots
-------------------------------------------------------------------------------

/-- An observation frame projects states in `S` into observables in `O`. -/
abbrev Frame (S O : Type) := S → O

/-- Two states are indistinguishable under frame `f` when they share the same observable. -/
def Indistinguishable {S O : Type} (f : Frame S O) (x y : S) : Prop :=
  f x = f y

/-- A blindspot of `f` is a pair of distinct states that `f` maps to the same observable. -/
def Blindspot {S O : Type} (f : Frame S O) (x y : S) : Prop :=
  x ≠ y ∧ f x = f y

/-- A frame is injective when distinct states always yield distinct observables. -/
def Injective {S O : Type} (f : Frame S O) : Prop :=
  ∀ x y, f x = f y → x = y

/-- A frame is blindspot-free when no pair of states forms a blindspot. -/
def BlindspotFree {S O : Type} (f : Frame S O) : Prop :=
  ∀ x y, ¬ Blindspot f x y

theorem indistinguishable_refl {S O : Type} (f : Frame S O) (x : S) :
    Indistinguishable f x x :=
  rfl

theorem indistinguishable_symm {S O : Type} {f : Frame S O} {x y : S}
    (h : Indistinguishable f x y) : Indistinguishable f y x :=
  Eq.symm h

theorem indistinguishable_trans {S O : Type} {f : Frame S O} {x y z : S}
    (h₁ : Indistinguishable f x y) (h₂ : Indistinguishable f y z) :
    Indistinguishable f x z :=
  Eq.trans h₁ h₂

theorem blindspot_symm {S O : Type} {f : Frame S O} {x y : S}
    (h : Blindspot f x y) : Blindspot f y x :=
  ⟨fun hyx => h.1 (Eq.symm hyx), Eq.symm h.2⟩

theorem blindspotFree_of_injective {S O : Type} {f : Frame S O}
    (hinj : Injective f) : BlindspotFree f :=
  fun _ _ hb => hb.1 (hinj _ _ hb.2)

theorem injective_of_blindspotFree {S O : Type} [DecidableEq S] {f : Frame S O}
    (hbf : BlindspotFree f) : Injective f := by
  intro x y hfx
  by_cases hxy : x = y
  · exact hxy
  · exact False.elim (hbf x y ⟨hxy, hfx⟩)

-------------------------------------------------------------------------------
-- 2. Frame refinement preorder & reframing monotonicity
-------------------------------------------------------------------------------

/-- Frame `f` refines `g` when every distinction made by `g` is already made by `f`. -/
def Refines {S O₁ O₂ : Type} (f : Frame S O₁) (g : Frame S O₂) : Prop :=
  ∀ x y, f x = f y → g x = g y

/-- Frame `g` factors through `f` when `g` is a deterministic post-processing of `f`. -/
def FactorsThrough {S O₁ O₂ : Type} (g : Frame S O₂) (f : Frame S O₁) : Prop :=
  ∃ h : O₁ → O₂, ∀ x, g x = h (f x)

theorem refines_refl {S O : Type} (f : Frame S O) : Refines f f :=
  fun _ _ h => h

theorem refines_trans {S O₁ O₂ O₃ : Type}
    {f : Frame S O₁} {g : Frame S O₂} {k : Frame S O₃}
    (h₁ : Refines f g) (h₂ : Refines g k) : Refines f k :=
  fun x y hfx => h₂ x y (h₁ x y hfx)

theorem refines_of_factorsThrough {S O₁ O₂ : Type}
    {f : Frame S O₁} {g : Frame S O₂}
    (hfac : FactorsThrough g f) : Refines f g := by
  rcases hfac with ⟨h, hcomm⟩
  intro x y hfx
  exact Eq.trans (hcomm x) (Eq.trans (congrArg h hfx) (Eq.symm (hcomm y)))

theorem blindspot_propagates {S O₁ O₂ : Type}
    {f : Frame S O₁} {g : Frame S O₂}
    (href : Refines f g) {x y : S} (hb : Blindspot f x y) :
    Blindspot g x y :=
  ⟨hb.1, href x y hb.2⟩

theorem blindspot_of_reframe {S O₁ O₂ : Type}
    (f : Frame S O₁) (h : O₁ → O₂) {x y : S} (hb : Blindspot f x y) :
    Blindspot (fun s => h (f s)) x y :=
  ⟨hb.1, congrArg h hb.2⟩

theorem no_left_inverse_of_blindspot {S O : Type} {f : Frame S O} {x y : S}
    (hb : Blindspot f x y) :
    ¬ ∃ r : O → S, ∀ s, r (f s) = s := by
  intro ⟨r, hr⟩
  have hxy : x = y := Eq.trans (Eq.symm (hr x)) (Eq.trans (congrArg r hb.2) (hr y))
  exact hb.1 hxy

-------------------------------------------------------------------------------
-- 3. Perspective composition: product frames & universal property
-------------------------------------------------------------------------------

/-- Joint observation frame combining `f` and `g` on the same state space. -/
def prodFrame {S O₁ O₂ : Type} (f : Frame S O₁) (g : Frame S O₂) : Frame S (O₁ × O₂) :=
  fun s => (f s, g s)

theorem refines_prod_left {S O₁ O₂ : Type} (f : Frame S O₁) (g : Frame S O₂) :
    Refines (prodFrame f g) f :=
  fun _ _ h => congrArg Prod.fst h

theorem refines_prod_right {S O₁ O₂ : Type} (f : Frame S O₁) (g : Frame S O₂) :
    Refines (prodFrame f g) g :=
  fun _ _ h => congrArg Prod.snd h

theorem refines_prod_intro {S O₁ O₂ O₃ : Type}
    {k : Frame S O₃} {f : Frame S O₁} {g : Frame S O₂}
    (hf : Refines k f) (hg : Refines k g) :
    Refines k (prodFrame f g) := by
  intro x y hk
  exact Prod.ext (hf x y hk) (hg x y hk)

theorem refines_prod_iff {S O₁ O₂ O₃ : Type}
    (k : Frame S O₃) (f : Frame S O₁) (g : Frame S O₂) :
    Refines k (prodFrame f g) ↔ Refines k f ∧ Refines k g :=
  ⟨fun h => ⟨refines_trans h (refines_prod_left f g), refines_trans h (refines_prod_right f g)⟩,
   fun ⟨hf, hg⟩ => refines_prod_intro hf hg⟩

theorem blindspot_prod_iff {S O₁ O₂ : Type}
    (f : Frame S O₁) (g : Frame S O₂) (x y : S) :
    Blindspot (prodFrame f g) x y ↔ Blindspot f x y ∧ Blindspot g x y :=
  ⟨fun hb => ⟨⟨hb.1, congrArg Prod.fst hb.2⟩, ⟨hb.1, congrArg Prod.snd hb.2⟩⟩,
   fun ⟨hbf, hbg⟩ => ⟨hbf.1, Prod.ext hbf.2 hbg.2⟩⟩

theorem injective_prod_of_left {S O₁ O₂ : Type}
    {f : Frame S O₁} (hf : Injective f) (g : Frame S O₂) :
    Injective (prodFrame f g) :=
  fun _ _ h => hf _ _ (congrArg Prod.fst h)

theorem injective_prod_of_right {S O₁ O₂ : Type}
    (f : Frame S O₁) {g : Frame S O₂} (hg : Injective g) :
    Injective (prodFrame f g) :=
  fun _ _ h => hg _ _ (congrArg Prod.snd h)

-------------------------------------------------------------------------------
-- 4. Frame-respecting properties & boundary objects (P18)
-------------------------------------------------------------------------------

/-- Predicate `P` respects frame `f` when `f`-indistinguishable states agree on `P`. -/
def RespectsFrame {S O : Type} (f : Frame S O) (P : S → Prop) : Prop :=
  ∀ x y, f x = f y → P x → P y

/-- A boundary object maps observables from two frames into a shared carrier `B`
    that agrees on every underlying state. -/
structure BoundaryObject (S O₁ O₂ B : Type) (f₁ : Frame S O₁) (f₂ : Frame S O₂) where
  proj₁ : O₁ → B
  proj₂ : O₂ → B
  commutes : ∀ s, proj₁ (f₁ s) = proj₂ (f₂ s)

theorem respectsFrame_of_refines {S O₁ O₂ : Type}
    {f : Frame S O₁} {g : Frame S O₂} {P : S → Prop}
    (href : Refines f g) (hP : RespectsFrame g P) :
    RespectsFrame f P :=
  fun x y hfx hx => hP x y (href x y hfx) hx

theorem respectsFrame_of_obs {S O : Type} (f : Frame S O) (Q : O → Prop) :
    RespectsFrame f (fun s => Q (f s)) := by
  intro x y hfx hQx
  rw [← hfx]
  exact hQx

theorem not_respectsFrame_of_blindspot_split {S O : Type}
    {f : Frame S O} {P : S → Prop} {x y : S}
    (heq : f x = f y) (hx : P x) (hny : ¬ P y) :
    ¬ RespectsFrame f P :=
  fun hresp => hny (hresp x y heq hx)

theorem boundaryObject_factors_both {S O₁ O₂ B : Type}
    {f₁ : Frame S O₁} {f₂ : Frame S O₂}
    (bo : BoundaryObject S O₁ O₂ B f₁ f₂) :
    FactorsThrough (fun s => bo.proj₁ (f₁ s)) f₁ ∧
    FactorsThrough (fun s => bo.proj₁ (f₁ s)) f₂ :=
  ⟨⟨bo.proj₁, fun _ => rfl⟩, ⟨bo.proj₂, bo.commutes⟩⟩

theorem boundaryObject_agrees_on_both {S O₁ O₂ B : Type}
    {f₁ : Frame S O₁} {f₂ : Frame S O₂}
    (bo : BoundaryObject S O₁ O₂ B f₁ f₂) {x y : S}
    (h : f₁ x = f₁ y ∨ f₂ x = f₂ y) :
    bo.proj₁ (f₁ x) = bo.proj₁ (f₁ y) := by
  cases h with
  | inl h₁ => exact congrArg bo.proj₁ h₁
  | inr h₂ =>
    exact Eq.trans (bo.commutes x)
      (Eq.trans (congrArg bo.proj₂ h₂) (Eq.symm (bo.commutes y)))

theorem boundaryObject_shared_invariant {S O₁ O₂ B : Type}
    {f₁ : Frame S O₁} {f₂ : Frame S O₂}
    (bo : BoundaryObject S O₁ O₂ B f₁ f₂) (Q : B → Prop) :
    RespectsFrame f₁ (fun s => Q (bo.proj₁ (f₁ s))) ∧
    RespectsFrame f₂ (fun s => Q (bo.proj₁ (f₁ s))) := by
  constructor
  · intro x y h₁ hQx
    have heq : bo.proj₁ (f₁ x) = bo.proj₁ (f₁ y) := congrArg bo.proj₁ h₁
    rw [← heq]
    exact hQx
  · intro x y h₂ hQx
    have heq : bo.proj₁ (f₁ x) = bo.proj₁ (f₁ y) :=
      boundaryObject_agrees_on_both bo (Or.inr h₂)
    rw [← heq]
    exact hQx

-------------------------------------------------------------------------------
-- 5. Constructive finite pigeonhole blindspot obstruction
-------------------------------------------------------------------------------

private def punch {n : Nat} (v y : Fin (n + 1)) (hne : y ≠ v) : Fin n :=
  if hlt : y.val < v.val then
    ⟨y.val, nat_lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.isLt)⟩
  else
    have hgt : v.val < y.val := by
      cases nat_lt_or_eq_or_gt y.val v.val with
      | inl h => exact False.elim (hlt h)
      | inr h =>
        cases h with
        | inl heq => exact False.elim (hne (Fin.ext heq))
        | inr hgt => exact hgt
    have hpos : 0 < y.val := Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt
    ⟨y.val - 1, nat_sub_one_lt hpos y.isLt⟩

private theorem punch_injective {n : Nat} (v : Fin (n + 1))
    {y₁ y₂ : Fin (n + 1)} (h₁ : y₁ ≠ v) (h₂ : y₂ ≠ v)
    (heq : punch v y₁ h₁ = punch v y₂ h₂) : y₁ = y₂ := by
  have hval : (punch v y₁ h₁).val = (punch v y₂ h₂).val := congrArg Fin.val heq
  unfold punch at hval
  split at hval
  · rename_i hlt₁
    split at hval
    · exact Fin.ext hval
    · rename_i hlt₂
      have hgt₂ : v.val < y₂.val := by
        cases nat_lt_or_eq_or_gt y₂.val v.val with
        | inl h => exact False.elim (hlt₂ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₂ (Fin.ext he))
          | inr hgt => exact hgt
      have hcontra : y₁.val < y₂.val - 1 := nat_lt_of_lt_of_lt_sub_one hlt₁ hgt₂
      rw [hval] at hcontra
      exact False.elim (Nat.lt_irrefl _ hcontra)
  · rename_i hlt₁
    split at hval
    · rename_i hlt₂
      have hgt₁ : v.val < y₁.val := by
        cases nat_lt_or_eq_or_gt y₁.val v.val with
        | inl h => exact False.elim (hlt₁ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₁ (Fin.ext he))
          | inr hgt => exact hgt
      have hcontra : y₂.val < y₁.val - 1 := nat_lt_of_lt_of_lt_sub_one hlt₂ hgt₁
      rw [← hval] at hcontra
      exact False.elim (Nat.lt_irrefl _ hcontra)
    · rename_i hlt₂
      have hgt₁ : v.val < y₁.val := by
        cases nat_lt_or_eq_or_gt y₁.val v.val with
        | inl h => exact False.elim (hlt₁ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₁ (Fin.ext he))
          | inr hgt => exact hgt
      have hgt₂ : v.val < y₂.val := by
        cases nat_lt_or_eq_or_gt y₂.val v.val with
        | inl h => exact False.elim (hlt₂ h)
        | inr h =>
          cases h with
          | inl he => exact False.elim (h₂ (Fin.ext he))
          | inr hgt => exact hgt
      have hpos₁ : 0 < y₁.val := Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt₁
      have hpos₂ : 0 < y₂.val := Nat.lt_of_le_of_lt (Nat.zero_le v.val) hgt₂
      exact Fin.ext (nat_eq_of_sub_one_eq hpos₁ hpos₂ hval)

private def finEmbed {n : Nat} (i : Fin (n + 1)) : Fin (n + 2) :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (n + 1))⟩

private def finTop (n : Nat) : Fin (n + 2) :=
  ⟨n + 1, Nat.lt_succ_self (n + 1)⟩

private theorem finEmbed_ne_top {n : Nat} (i : Fin (n + 1)) :
    finEmbed i ≠ finTop n := by
  intro heq
  have hv : i.val = n + 1 := congrArg (Fin.val : Fin (n + 2) → Nat) heq
  have hlt : i.val < n + 1 := i.isLt
  rw [hv] at hlt
  exact Nat.lt_irrefl (n + 1) hlt

private theorem finEmbed_injective {n : Nat} {i j : Fin (n + 1)}
    (h : finEmbed i = finEmbed j) : i = j :=
  Fin.ext (congrArg (Fin.val : Fin (n + 2) → Nat) h)

private theorem findMatch {n : Nat} (f : Frame (Fin (n + 2)) (Fin (n + 1))) :
    ∀ (k : Nat), k ≤ n + 1 →
    (∃ i : Fin (n + 1), f (finEmbed i) = f (finTop n)) ∨
    (∀ i : Fin (n + 1), i.val < k → f (finEmbed i) ≠ f (finTop n))
  | 0, _ => Or.inr (fun i hlt => False.elim (Nat.not_lt_zero i.val hlt))
  | k + 1, hk =>
    let idx : Fin (n + 1) := ⟨k, hk⟩
    if hEq : f (finEmbed idx) = f (finTop n) then
      Or.inl ⟨idx, hEq⟩
    else
      match findMatch f k (Nat.le_of_lt hk) with
      | Or.inl found => Or.inl found
      | Or.inr hprev =>
        Or.inr (fun i hlt =>
          match nat_lt_or_eq_or_gt i.val k with
          | Or.inl hlt' => hprev i hlt'
          | Or.inr (Or.inl heq) =>
            have hidx : i = idx := Fin.ext heq
            fun hfi => hEq (Eq.trans (congrArg (fun j => f (finEmbed j)) (Eq.symm hidx)) hfi)
          | Or.inr (Or.inr hgt) =>
            False.elim (Nat.not_le_of_gt hgt (Nat.le_of_lt_succ hlt)))

/-- Constructive finite pigeonhole obstruction: every compressing frame from
    `n + 1` states into `n` observables must have a blindspot. -/
private theorem pigeonholeBlindspotAux :
    ∀ (n : Nat) (f : Frame (Fin (n + 1)) (Fin n)),
      ∃ x y : Fin (n + 1), Blindspot f x y
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f =>
    match findMatch f (n + 1) (Nat.le_refl (n + 1)) with
    | Or.inl ⟨i, hEq⟩ =>
      ⟨finEmbed i, finTop n, finEmbed_ne_top i, hEq⟩
    | Or.inr hneAll =>
      let hne : ∀ i : Fin (n + 1), f (finEmbed i) ≠ f (finTop n) :=
        fun i => hneAll i i.isLt
      let g : Frame (Fin (n + 1)) (Fin n) :=
        fun i => punch (f (finTop n)) (f (finEmbed i)) (hne i)
      match pigeonholeBlindspotAux n g with
      | ⟨x, y, hxy, hgx⟩ =>
        have hfx : f (finEmbed x) = f (finEmbed y) :=
          punch_injective (f (finTop n)) (hne x) (hne y) hgx
        have hnexy : finEmbed x ≠ finEmbed y :=
          fun he => hxy (finEmbed_injective he)
        ⟨finEmbed x, finEmbed y, hnexy, hfx⟩

/-- Constructive finite pigeonhole obstruction, packaged as the public theorem
    frozen by the exhibit manifest. -/
theorem pigeonhole_blindspot :
    ∀ (n : Nat) (f : Frame (Fin (n + 1)) (Fin n)),
      ∃ x y : Fin (n + 1), Blindspot f x y := pigeonholeBlindspotAux

/-- No compressing frame from `Fin (n + 1)` to `Fin n` can be injective. -/
theorem no_injective_compressing_frame (n : Nat) (f : Frame (Fin (n + 1)) (Fin n)) :
    ¬ Injective f := by
  intro hinj
  rcases pigeonhole_blindspot n f with ⟨x, y, hne, hfx⟩
  exact hne (hinj x y hfx)

-------------------------------------------------------------------------------
-- 6. Concrete exhibits: multi-perspective disambiguation & boundary object
-------------------------------------------------------------------------------

/-- First-coordinate frame on `Bool × Bool`. -/
def fstFrame : Frame (Bool × Bool) Bool := Prod.fst

/-- Second-coordinate frame on `Bool × Bool`. -/
def sndFrame : Frame (Bool × Bool) Bool := Prod.snd

theorem fstFrame_has_blindspot : ∃ x y, Blindspot fstFrame x y :=
  ⟨(false, false), (false, true),
   fun h => Bool.noConfusion (congrArg Prod.snd h),
   rfl⟩

theorem sndFrame_has_blindspot : ∃ x y, Blindspot sndFrame x y :=
  ⟨(false, false), (true, false),
   fun h => Bool.noConfusion (congrArg Prod.fst h),
   rfl⟩

theorem prod_fst_snd_injective : Injective (prodFrame fstFrame sndFrame) := by
  intro x y h
  exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem prod_fst_snd_blindspotFree : BlindspotFree (prodFrame fstFrame sndFrame) :=
  blindspotFree_of_injective prod_fst_snd_injective

/-- Multi-perspective disambiguation: two individually blind frames compose into
    a blindspot-free joint frame. -/
theorem multi_perspective_disambiguation :
    (∃ x y, Blindspot fstFrame x y) ∧
    (∃ x y, Blindspot sndFrame x y) ∧
    BlindspotFree (prodFrame fstFrame sndFrame) :=
  ⟨fstFrame_has_blindspot, sndFrame_has_blindspot, prod_fst_snd_blindspotFree⟩

/-- Left two-coordinate view on a three-component state `(a, b, c)`. -/
def leftView : Frame (Nat × Nat × Nat) (Nat × Nat) :=
  fun s => (s.1, s.2.1)

/-- Right two-coordinate view on a three-component state `(a, b, c)`. -/
def rightView : Frame (Nat × Nat × Nat) (Nat × Nat) :=
  fun s => (s.2.1, s.2.2)

/-- Boundary object extracting the shared middle coordinate `b` from either view. -/
def sharedMidBoundary :
    BoundaryObject (Nat × Nat × Nat) (Nat × Nat) (Nat × Nat) Nat leftView rightView where
  proj₁ := Prod.snd
  proj₂ := Prod.fst
  commutes := fun _ => rfl

/-- Middle-coordinate predicates are well-defined in both `leftView` and `rightView`. -/
theorem sharedMid_invariant (Q : Nat → Prop) :
    RespectsFrame leftView (fun s => Q s.2.1) ∧
    RespectsFrame rightView (fun s => Q s.2.1) :=
  boundaryObject_shared_invariant sharedMidBoundary Q

/-- Left-only predicate `s.1 = 0` is NOT respected by `rightView`. -/
theorem fstProp_not_respects_rightView :
    ¬ RespectsFrame rightView (fun s : Nat × Nat × Nat => s.1 = 0) :=
  not_respectsFrame_of_blindspot_split
    (f := rightView)
    (P := fun s : Nat × Nat × Nat => s.1 = 0)
    (x := (0, 0, 0))
    (y := (1, 0, 0))
    rfl
    rfl
    (fun h => Nat.noConfusion h)

end HummblFormalization.PerspectiveExhibit
