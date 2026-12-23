import Init

/-!
# Composition exhibit — interface contracts, refinement monotonicity, and emergence

Deepening exhibit for the Base120 **CO** (Composition) family. Formalizes
precondition/postcondition interface contracts (`Contract A B`), sequential and
parallel component composition (`seqComp`, `parComp`), the middle-four
interchange law, Liskov-style contract refinement and substitutability, a
concrete emergence separation witness, and a counterexample showing that
interface compatibility is strictly necessary for compositional soundness.

## Main results

1. **Operational composition laws (pointwise, zero-axiom without `funext`)**:
   sequential associativity (`seqComp_assoc`), left/right identities
   (`seqComp_id_left`, `seqComp_id_right`), and the sequential/parallel
   middle-four interchange law (`parComp_seqComp_interchange`).
2. **Modular contract composition**: when two contracts satisfy interface
   compatibility (`Compatible c₁ c₂`), satisfying components compose to satisfy
   `seqContract c₁ c₂` (`satisfies_seq`); independent components compose cleanly
   under `parContract` (`satisfies_par`); sequential contract postconditions are
   associative (`seqContract_assoc_post_iff`) with `idContract` as left/right
   unit; pairwise compatibility (`Compatible c₁ c₂` and `Compatible c₂ c₃`)
   lifts to `Compatible (seqContract c₁ c₂) c₃` (`compatible_seq_right`).
3. **Contract refinement & substitutability**: `RefinesContract` (contravariant
   precondition, covariant postcondition) is a preorder (`refinesContract_refl`,
   `refinesContract_trans`), preserves implementation satisfaction
   (`satisfies_of_refines`), and is monotone under both compatible sequential
   composition (`seqContract_mono`) and parallel composition (`parContract_mono`).
4. **Emergence separation & order sensitivity**:
   * `setFstTrue` and `setSndTrue` on `Bool × Bool` individually fail
     `bothTrueContract`, yet their sequential composition satisfies it
     (`emergence_separation`).
   * `addOne` and `double` on `Nat` demonstrate non-commutativity of sequential
     composition (`seqComp_not_comm_witness`).
5. **Load-bearing interface compatibility**: `constZero` satisfies `produceZero`
   and `posOrZero` satisfies `requirePos`, yet `Compatible produceZero requirePos`
   fails (`not_compatible_zero_pos`) and their composition fails
   `seqContract produceZero requirePos` (`incompatible_composition_fails`).

## What this is NOT

* Not the full Base120 CO1–CO20 cognitive heuristic catalog or a `World → World`
  algebra.
* Not a dependent session-type system, concurrent shared-memory Hoare logic, or
  empirical measure of real-world organizational synergy.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CompositionExhibit

-------------------------------------------------------------------------------
-- 1. Operational composition & interface contracts
-------------------------------------------------------------------------------

/-- Precondition/postcondition interface contract for maps `A → B`. -/
structure Contract (A B : Type) where
  pre : A → Prop
  post : A → B → Prop

/-- Function `f` satisfies contract `c` when every valid input yields a valid output. -/
def Satisfies {A B : Type} (f : A → B) (c : Contract A B) : Prop :=
  ∀ a, c.pre a → c.post a (f a)

/-- Identity contract accepting all inputs and requiring exact preservation. -/
def idContract (A : Type) : Contract A A where
  pre := fun _ => True
  post := fun a b => b = a

/-- Sequential composition in pipeline order: apply `f`, then `g`. -/
def seqComp {A B C : Type} (f : A → B) (g : B → C) : A → C :=
  fun a => g (f a)

/-- Parallel product composition applying `f₁` and `f₂` to independent coordinates. -/
def parComp {A₁ A₂ B₁ B₂ : Type} (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) :
    A₁ × A₂ → B₁ × B₂ :=
  fun p => (f₁ p.1, f₂ p.2)

theorem seqComp_assoc {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) (a : A) :
    seqComp (seqComp f g) h a = seqComp f (seqComp g h) a :=
  rfl

theorem seqComp_id_left {A B : Type} (f : A → B) (a : A) :
    seqComp id f a = f a :=
  rfl

theorem seqComp_id_right {A B : Type} (f : A → B) (a : A) :
    seqComp f id a = f a :=
  rfl

theorem parComp_id {A₁ A₂ : Type} (p : A₁ × A₂) :
    parComp (id : A₁ → A₁) (id : A₂ → A₂) p = p :=
  rfl

/-- Middle-four interchange law relating sequential and parallel composition. -/
theorem parComp_seqComp_interchange {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) (g₁ : B₁ → C₁) (g₂ : B₂ → C₂) (p : A₁ × A₂) :
    seqComp (parComp f₁ f₂) (parComp g₁ g₂) p =
    parComp (seqComp f₁ g₁) (seqComp f₂ g₂) p :=
  rfl

theorem satisfies_id {A : Type} : Satisfies (id : A → A) (idContract A) :=
  fun _ _ => rfl

-------------------------------------------------------------------------------
-- 2. Sequential & parallel contract composition
-------------------------------------------------------------------------------

/-- Interface compatibility: every output permitted by `c₁` satisfies `c₂`'s precondition. -/
def Compatible {A B C : Type} (c₁ : Contract A B) (c₂ : Contract B C) : Prop :=
  ∀ a b, c₁.pre a → c₁.post a b → c₂.pre b

/-- Sequential composition of two interface contracts. -/
def seqContract {A B C : Type} (c₁ : Contract A B) (c₂ : Contract B C) :
    Contract A C where
  pre := fun a => c₁.pre a
  post := fun a c => ∃ b, c₁.post a b ∧ c₂.post b c

/-- Parallel composition of two independent interface contracts. -/
def parContract {A₁ A₂ B₁ B₂ : Type}
    (c₁ : Contract A₁ B₁) (c₂ : Contract A₂ B₂) :
    Contract (A₁ × A₂) (B₁ × B₂) where
  pre := fun p => c₁.pre p.1 ∧ c₂.pre p.2
  post := fun p q => c₁.post p.1 q.1 ∧ c₂.post p.2 q.2

/-- Modular sequential compositionality: compatible components compose soundly. -/
theorem satisfies_seq {A B C : Type}
    {f : A → B} {g : B → C}
    {c₁ : Contract A B} {c₂ : Contract B C}
    (hcompat : Compatible c₁ c₂)
    (hf : Satisfies f c₁) (hg : Satisfies g c₂) :
    Satisfies (seqComp f g) (seqContract c₁ c₂) := by
  intro a ha
  have hfb : c₁.post a (f a) := hf a ha
  have hpre2 : c₂.pre (f a) := hcompat a (f a) ha hfb
  exact ⟨f a, hfb, hg (f a) hpre2⟩

/-- Modular parallel compositionality: independent components compose without interference. -/
theorem satisfies_par {A₁ A₂ B₁ B₂ : Type}
    {f₁ : A₁ → B₁} {f₂ : A₂ → B₂}
    {c₁ : Contract A₁ B₁} {c₂ : Contract A₂ B₂}
    (h₁ : Satisfies f₁ c₁) (h₂ : Satisfies f₂ c₂) :
    Satisfies (parComp f₁ f₂) (parContract c₁ c₂) :=
  fun p ⟨hp₁, hp₂⟩ => ⟨h₁ p.1 hp₁, h₂ p.2 hp₂⟩

theorem seqContract_assoc_post_iff {A B C D : Type}
    (c₁ : Contract A B) (c₂ : Contract B C) (c₃ : Contract C D)
    (a : A) (d : D) :
    (seqContract (seqContract c₁ c₂) c₃).post a d ↔
    (seqContract c₁ (seqContract c₂ c₃)).post a d := by
  constructor
  · intro ⟨c, ⟨b, h1, h2⟩, h3⟩
    exact ⟨b, h1, ⟨c, h2, h3⟩⟩
  · intro ⟨b, h1, ⟨c, h2, h3⟩⟩
    exact ⟨c, ⟨b, h1, h2⟩, h3⟩

theorem seqContract_id_left_post_iff {A B : Type}
    (c : Contract A B) (a : A) (b : B) :
    (seqContract (idContract A) c).post a b ↔ c.post a b := by
  constructor
  · intro ⟨a', ha', hc⟩
    rw [← ha']
    exact hc
  · intro hc
    exact ⟨a, rfl, hc⟩

theorem seqContract_id_right_post_iff {A B : Type}
    (c : Contract A B) (a : A) (b : B) :
    (seqContract c (idContract B)).post a b ↔ c.post a b := by
  constructor
  · intro ⟨b', hc, hb'⟩
    rw [hb']
    exact hc
  · intro hc
    exact ⟨b, hc, rfl⟩

/-- Given pairwise compatibility (`Compatible c₁ c₂` and `Compatible c₂ c₃`),
    the composed contract `seqContract c₁ c₂` is compatible with `c₃`. -/
theorem compatible_seq_right {A B C D : Type}
    {c₁ : Contract A B} {c₂ : Contract B C} {c₃ : Contract C D}
    (h12 : Compatible c₁ c₂) (h23 : Compatible c₂ c₃) :
    Compatible (seqContract c₁ c₂) c₃ := by
  intro a c ha ⟨b, h1, h2⟩
  exact h23 b c (h12 a b ha h1) h2

/-- Parallel composition preserves interface compatibility coordinate-wise. -/
theorem compatible_par {A₁ A₂ B₁ B₂ C₁ C₂ : Type}
    {c₁ : Contract A₁ B₁} {c₂ : Contract A₂ B₂}
    {d₁ : Contract B₁ C₁} {d₂ : Contract B₂ C₂}
    (h₁ : Compatible c₁ d₁) (h₂ : Compatible c₂ d₂) :
    Compatible (parContract c₁ c₂) (parContract d₁ d₂) :=
  fun a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ => ⟨h₁ a.1 b.1 ha₁ hb₁, h₂ a.2 b.2 ha₂ hb₂⟩

-------------------------------------------------------------------------------
-- 3. Contract refinement & Liskov-style substitutability
-------------------------------------------------------------------------------

/-- `cStrong` refines `cWeak` when it accepts at least every `cWeak`-valid input
    and guarantees a stronger postcondition on those inputs. -/
def RefinesContract {A B : Type} (cStrong cWeak : Contract A B) : Prop :=
  (∀ a, cWeak.pre a → cStrong.pre a) ∧
  (∀ a b, cWeak.pre a → cStrong.post a b → cWeak.post a b)

theorem refinesContract_refl {A B : Type} (c : Contract A B) :
    RefinesContract c c :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

theorem refinesContract_trans {A B : Type}
    {c₁ c₂ c₃ : Contract A B}
    (h₁₂ : RefinesContract c₁ c₂) (h₂₃ : RefinesContract c₂ c₃) :
    RefinesContract c₁ c₃ :=
  ⟨fun a h3 => h₁₂.1 a (h₂₃.1 a h3),
   fun a b h3 h1 => h₂₃.2 a b h3 (h₁₂.2 a b (h₂₃.1 a h3) h1)⟩

/-- Substitutability: any implementation meeting a stronger contract meets every weaker one. -/
theorem satisfies_of_refines {A B : Type}
    {f : A → B} {cStrong cWeak : Contract A B}
    (href : RefinesContract cStrong cWeak)
    (hf : Satisfies f cStrong) :
    Satisfies f cWeak :=
  fun a ha => href.2 a (f a) ha (hf a (href.1 a ha))

/-- Sequential contract composition is monotone under refinement when the weaker
    interface is compatible. -/
theorem seqContract_mono {A B C : Type}
    {c₁Strong c₁Weak : Contract A B}
    {c₂Strong c₂Weak : Contract B C}
    (h₁ : RefinesContract c₁Strong c₁Weak)
    (h₂ : RefinesContract c₂Strong c₂Weak)
    (hcompatWeak : Compatible c₁Weak c₂Weak) :
    RefinesContract (seqContract c₁Strong c₂Strong) (seqContract c₁Weak c₂Weak) := by
  constructor
  · intro a ha
    exact h₁.1 a ha
  · intro a c ha ⟨b, hb₁, hb₂⟩
    have hweak₁ : c₁Weak.post a b := h₁.2 a b ha hb₁
    have hpre₂ : c₂Weak.pre b := hcompatWeak a b ha hweak₁
    have hweak₂ : c₂Weak.post b c := h₂.2 b c hpre₂ hb₂
    exact ⟨b, hweak₁, hweak₂⟩

/-- Parallel contract composition is unconditionally monotone under refinement. -/
theorem parContract_mono {A₁ A₂ B₁ B₂ : Type}
    {c₁Strong c₁Weak : Contract A₁ B₁}
    {c₂Strong c₂Weak : Contract A₂ B₂}
    (h₁ : RefinesContract c₁Strong c₁Weak)
    (h₂ : RefinesContract c₂Strong c₂Weak) :
    RefinesContract (parContract c₁Strong c₂Strong) (parContract c₁Weak c₂Weak) :=
  ⟨fun p ⟨h1, h2⟩ => ⟨h₁.1 p.1 h1, h₂.1 p.2 h2⟩,
   fun p q ⟨h1, h2⟩ ⟨hq1, hq2⟩ => ⟨h₁.2 p.1 q.1 h1 hq1, h₂.2 p.2 q.2 h2 hq2⟩⟩

/-- End-to-end modular substitution: refined implementations in a compatible
    pipeline satisfy the weakened composite contract. -/
theorem modular_substitution_sound {A B C : Type}
    {f : A → B} {g : B → C}
    {c₁Strong c₁Weak : Contract A B}
    {c₂Strong c₂Weak : Contract B C}
    (h₁ : RefinesContract c₁Strong c₁Weak)
    (h₂ : RefinesContract c₂Strong c₂Weak)
    (hcompatStrong : Compatible c₁Strong c₂Strong)
    (hcompatWeak : Compatible c₁Weak c₂Weak)
    (hf : Satisfies f c₁Strong) (hg : Satisfies g c₂Strong) :
    Satisfies (seqComp f g) (seqContract c₁Weak c₂Weak) :=
  satisfies_of_refines
    (seqContract_mono h₁ h₂ hcompatWeak)
    (satisfies_seq hcompatStrong hf hg)

-------------------------------------------------------------------------------
-- 4. Concrete emergence separation & order-sensitivity exhibits (CO5)
-------------------------------------------------------------------------------

/-- Component setting the first Boolean flag to `true` while leaving the second unchanged. -/
def setFstTrue (p : Bool × Bool) : Bool × Bool := (true, p.2)

/-- Component setting the second Boolean flag to `true` while leaving the first unchanged. -/
def setSndTrue (p : Bool × Bool) : Bool × Bool := (p.1, true)

/-- Target contract requiring both flags to be `true` for every input state. -/
def bothTrueContract : Contract (Bool × Bool) (Bool × Bool) where
  pre := fun _ => True
  post := fun _ q => q = (true, true)

theorem setFstTrue_not_bothTrue : ¬ Satisfies setFstTrue bothTrueContract := by
  intro hsat
  have h := hsat (false, false) trivial
  exact Bool.noConfusion (congrArg Prod.snd h)

theorem setSndTrue_not_bothTrue : ¬ Satisfies setSndTrue bothTrueContract := by
  intro hsat
  have h := hsat (false, false) trivial
  exact Bool.noConfusion (congrArg Prod.fst h)

theorem composed_satisfies_bothTrue :
    Satisfies (seqComp setFstTrue setSndTrue) bothTrueContract :=
  fun _ _ => rfl

/-- Emergence separation: neither component satisfies `bothTrueContract` alone,
    yet their sequential composition satisfies it for all inputs. -/
theorem emergence_separation :
    ¬ Satisfies setFstTrue bothTrueContract ∧
    ¬ Satisfies setSndTrue bothTrueContract ∧
    Satisfies (seqComp setFstTrue setSndTrue) bothTrueContract :=
  ⟨setFstTrue_not_bothTrue, setSndTrue_not_bothTrue, composed_satisfies_bothTrue⟩

/-- Simple arithmetic components demonstrating sequential order sensitivity. -/
def addOne (n : Nat) : Nat := n + 1
def doubleNat (n : Nat) : Nat := n + n

theorem seqComp_not_comm_witness :
    seqComp addOne doubleNat 1 ≠ seqComp doubleNat addOne 1 := by
  intro h
  have h1 : (4 : Nat) = 3 := h
  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h1)))

-------------------------------------------------------------------------------
-- 5. Load-bearing interface compatibility counterexample
-------------------------------------------------------------------------------

/-- Producer contract guaranteeing output `0`. -/
def produceZero : Contract Nat Nat where
  pre := fun _ => True
  post := fun _ b => b = 0

/-- Consumer contract requiring strictly positive input and returning it unchanged. -/
def requirePos : Contract Nat Nat where
  pre := fun b => 0 < b
  post := fun b c => c = b

/-- Producer implementation always returning `0`. -/
def constZero (_ : Nat) : Nat := 0

/-- Consumer implementation matching `requirePos` on positive inputs and returning `99` on `0`. -/
def posOrFallback (n : Nat) : Nat :=
  match n with
  | 0 => 99
  | k + 1 => k + 1

theorem not_compatible_zero_pos : ¬ Compatible produceZero requirePos := by
  intro hcompat
  have hlt : 0 < 0 := hcompat 0 0 trivial rfl
  exact Nat.lt_irrefl 0 hlt

theorem constZero_satisfies_produceZero : Satisfies constZero produceZero :=
  fun _ _ => rfl

theorem posOrFallback_satisfies_requirePos : Satisfies posOrFallback requirePos := by
  intro b hb
  cases b with
  | zero => exact False.elim (Nat.lt_irrefl 0 hb)
  | succ k => rfl

/-- Compatibility is load-bearing: both components satisfy their local contracts,
    yet their composition fails `seqContract produceZero requirePos`. -/
theorem incompatible_composition_fails :
    Satisfies constZero produceZero ∧
    Satisfies posOrFallback requirePos ∧
    ¬ Compatible produceZero requirePos ∧
    ¬ Satisfies (seqComp constZero posOrFallback) (seqContract produceZero requirePos) := by
  refine ⟨constZero_satisfies_produceZero, posOrFallback_satisfies_requirePos,
          not_compatible_zero_pos, ?_⟩
  intro hsat
  rcases hsat 0 trivial with ⟨b, hb0, h99⟩
  rw [hb0] at h99
  exact Nat.noConfusion h99

end HummblFormalization.CompositionExhibit
