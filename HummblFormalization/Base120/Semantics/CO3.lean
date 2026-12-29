import Init

/-!
# CO3 · Functional Composition

The registry defines CO3 as “Chain pure operations where output of one becomes input of next”. Sources in hummbl-io/base120 at
`0893dbb616731d4f3435de9d658fe99a13c7e487` are
`Base120_Canonical_Model_Registry.yaml` (blob `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0`)
and `base120/operators/co/co3.py` (blob `abfc3bffe16a02f57e71e8ca6dafb5c16c65f4b0`).

Steps 1–3 use typed pure stages. Steps 4–5 test a particular desired
transformation, recovering the original input. The second stage only has
to distinguish values the first can actually produce. We test that boundary
and the order risk in pitfalls 3–4. Parent record `base120-co3-defined`.

## Result

A two-stage chain distinguishes all inputs exactly when the first stage
distinguishes all inputs and the second separates all reachable intermediate
values. The necessity proof recovers both properties from the chain alone.
The Boolean witnesses isolate failures of each condition. Predecessor maps 0 and 1 to 0.
Of those two inputs, only 1 is reachable after successor.

## What this is not

All functions are total and deterministic. Types enforce boundary matching.
We do not detect mismatched types in untyped code, test for side effects,
model evaluation cost, or supply a general inverse algorithm. Preserving
input distinctions is one specification. A lossy transformation can be
intentional. No empirical benefit is established.
-/

namespace HummblFormalization.Base120.Semantics.CO3

variable {α β γ : Type}

def chain (f : α → β) (g : β → γ) (x : α) := g (f x)

def separates (f : α → β) := ∀ x y, f x = f y → x = y

def reachable (f : α → β) (u : β) := ∃ x, f x = u

def separatesOnImage (f : α → β) (g : β → γ) :=
  ∀ u v, reachable f u → reachable f v → g u = g v → u = v

theorem exact_criterion (f : α → β) (g : β → γ) :
    separates (chain f g) ↔ separates f ∧ separatesOnImage f g := by
  constructor
  · intro h
    constructor
    · intro x y eq
      exact h x y (congrArg g eq)
    · intro u v hu hv eq
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      exact congrArg f (h x y eq)
  · rintro ⟨hf, hg⟩ x y eq
    exact hf x y (hg (f x) (f y) ⟨x, rfl⟩ ⟨y, rfl⟩ eq)

theorem reverse_stages (f : α → β) (g : β → γ) (undoF : β → α) (undoG : γ → β)
    (first : ∀ x, undoF (f x) = x)
    (second : ∀ u, reachable f u → undoG (g u) = u) (x : α) :
    chain undoG undoF (chain f g x) = x := by
  unfold chain
  rw [second (f x) ⟨x, rfl⟩, first]

def erase (_ : Bool) := false

theorem lost_at_first :
    ¬ separates erase ∧ separatesOnImage erase id ∧ ¬ separates (chain erase id) ∧
      (∀ u, reachable erase u → id (id u) = u) ∧ chain id id (chain erase id true) ≠ true := by
  refine ⟨fun h => ?_, fun _ _ _ _ h => h, fun h => ?_, fun _ _ => rfl, by decide⟩
  · exact Bool.false_ne_true (h false true rfl)
  · exact Bool.false_ne_true (h false true rfl)

theorem lost_at_second :
    separates (@id Bool) ∧ ¬ separatesOnImage id erase ∧ ¬ separates (chain id erase) ∧
      (∀ x : Bool, id (id x) = x) ∧ chain id id (chain id erase true) ≠ true := by
  refine ⟨fun _ _ h => h, fun h => ?_, fun h => ?_, fun _ => rfl, by decide⟩
  · exact Bool.false_ne_true (h false true ⟨false, rfl⟩ ⟨true, rfl⟩ rfl)
  · exact Bool.false_ne_true (h false true rfl)

theorem reachable_suffices :
    separates (chain Nat.succ Nat.pred) ∧ ¬ separates Nat.pred := by
  constructor
  · intro x y h
    exact h
  · intro h
    exact Nat.zero_ne_one (h 0 1 rfl)

theorem collision_survives (f : α → β) (x y : α) (loss : f x = f y) :
    ∀ g : β → γ, chain f g x = chain f g y := by
  intro g
  exact congrArg g loss

theorem order_matters (x : Nat) :
    chain Nat.succ (fun n => 2 * n) x = chain (fun n => 2 * n) Nat.succ x + 1 := by
  simp only [chain]
  omega

end HummblFormalization.Base120.Semantics.CO3
