import HummblFormalization.Linguistics
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Prod

/-!
# The agreement model as a context-free grammar (Mathlib `Computability`)

`HummblFormalization.Linguistics` decides subject–verb agreement with a typed
parser. This module states the same constraint as a **context-free grammar**,
using Mathlib's `ContextFreeGrammar`, and proves the two descriptions coincide:

* nonterminals `S`, `NP f`, `VP f`, indexed by the feature bundle `f`;
* rules `S → NP f VP f`, `NP f → noun f`, `VP f → verb f` for every `f`.

Main results:

* `mem_language_iff_agrees`: `[noun a, verb b]` is in the grammar's language
  exactly when `agrees a b`;
* `mem_language_iff`: every word of the language is a two-word agreeing clause;
* `parseClause_isSome_iff_mem_language`: the typed parser succeeds exactly on
  the grammar's language.

The "only if" directions rest on an invariant (`Reachable`) over every sentential
form the grammar can derive. No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Linguistics.AgreementGrammar

instance : Fintype Number :=
  ⟨{.singular, .plural}, by intro x; cases x <;> simp⟩

instance : Fintype Person :=
  ⟨{.first, .second, .third}, by intro x; cases x <;> simp⟩

instance : Fintype Features :=
  Fintype.ofEquiv (Number × Person)
    ⟨fun p => ⟨p.1, p.2⟩, fun f => (f.number, f.person), fun _ => rfl, fun _ => rfl⟩

/-- Terminal symbols: a word token tagged with its category and features. -/
inductive Word where
  | noun : Features → Word
  | verb : Features → Word
  deriving DecidableEq

/-- Nonterminal symbols. -/
inductive NT where
  | s : NT
  | np : Features → NT
  | vp : Features → NT
  deriving DecidableEq

abbrev Sym := Symbol Word NT

def sRule (f : Features) : ContextFreeRule Word NT :=
  ⟨.s, [.nonterminal (.np f), .nonterminal (.vp f)]⟩

def npRule (f : Features) : ContextFreeRule Word NT :=
  ⟨.np f, [.terminal (.noun f)]⟩

def vpRule (f : Features) : ContextFreeRule Word NT :=
  ⟨.vp f, [.terminal (.verb f)]⟩

def rules : Finset (ContextFreeRule Word NT) :=
  Finset.univ.image sRule ∪ Finset.univ.image npRule ∪ Finset.univ.image vpRule

/-- The agreement grammar. -/
abbrev grammar : ContextFreeGrammar Word := ⟨NT, .s, rules⟩

lemma mem_rules {r : ContextFreeRule Word NT} :
    r ∈ rules ↔ (∃ f, sRule f = r) ∨ (∃ f, npRule f = r) ∨ (∃ f, vpRule f = r) := by
  simp [rules]

/-! ## Single-step inversion -/

lemma rewrites_singleton {r : ContextFreeRule Word NT} {x : Sym} {v : List Sym}
    (h : r.Rewrites [x] v) : x = .nonterminal r.input ∧ v = r.output := by
  cases h with
  | head s => simp
  | cons _ h => cases h

lemma rewrites_pair {r : ContextFreeRule Word NT} {x y : Sym} {v : List Sym}
    (h : r.Rewrites [x, y] v) :
    (x = .nonterminal r.input ∧ v = r.output ++ [y]) ∨
      (y = .nonterminal r.input ∧ v = x :: r.output) := by
  cases h with
  | head s => exact Or.inl ⟨rfl, rfl⟩
  | cons _ h =>
      obtain ⟨h1, h2⟩ := rewrites_singleton h
      exact Or.inr ⟨h1, by rw [h2]⟩

/-! ## The reachable sentential forms -/

/-- Every sentential form the grammar can derive from `S` has one of these shapes. -/
def Reachable (u : List Sym) : Prop :=
  u = [.nonterminal .s] ∨
    ∃ f, u = [.nonterminal (.np f), .nonterminal (.vp f)] ∨
      u = [.terminal (.noun f), .nonterminal (.vp f)] ∨
      u = [.nonterminal (.np f), .terminal (.verb f)] ∨
      u = [.terminal (.noun f), .terminal (.verb f)]

lemma reachable_produces {u v : List Sym} (hu : Reachable u) (h : grammar.Produces u v) :
    Reachable v := by
  obtain ⟨r, hr, hrw⟩ := h
  rcases mem_rules.mp hr with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩ <;>
    rcases hu with rfl | ⟨f, rfl | rfl | rfl | rfl⟩
  -- `S` rewritten by an `S`-rule: the only productive start.
  · obtain ⟨-, rfl⟩ := rewrites_singleton hrw
    exact Or.inr ⟨g, Or.inl rfl⟩
  all_goals first
    | (obtain ⟨h1, -⟩ := rewrites_singleton hrw; simp [npRule, vpRule] at h1)
    | (rcases rewrites_pair hrw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp [sRule, npRule, vpRule] at h1 <;>
        subst h1 <;>
        exact Or.inr ⟨f, by simp [npRule, vpRule]⟩)

lemma reachable_of_derives {v : List Sym} (h : grammar.Derives [.nonterminal .s] v) :
    Reachable v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih => exact reachable_produces ih hstep

/-! ## The language -/

theorem mem_language_of_features (f : Features) :
    [Word.noun f, Word.verb f] ∈ grammar.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have h1 : grammar.Produces [.nonterminal .s]
      [.nonterminal (.np f), .nonterminal (.vp f)] :=
    ⟨sRule f, mem_rules.mpr (Or.inl ⟨f, rfl⟩), by
      simpa [sRule] using ContextFreeRule.Rewrites.head (r := sRule f) []⟩
  have h2 : grammar.Produces [.nonterminal (.np f), .nonterminal (.vp f)]
      [.terminal (.noun f), .nonterminal (.vp f)] :=
    ⟨npRule f, mem_rules.mpr (Or.inr (Or.inl ⟨f, rfl⟩)), by
      simpa [npRule] using ContextFreeRule.Rewrites.head (r := npRule f) [.nonterminal (.vp f)]⟩
  have h3 : grammar.Produces [.terminal (.noun f), .nonterminal (.vp f)]
      [.terminal (.noun f), .terminal (.verb f)] :=
    ⟨vpRule f, mem_rules.mpr (Or.inr (Or.inr ⟨f, rfl⟩)), by
      simpa [vpRule] using
        ContextFreeRule.Rewrites.cons (.terminal (.noun f))
          (ContextFreeRule.Rewrites.head (r := vpRule f) [])⟩
  exact ((ContextFreeGrammar.Produces.single h1).trans
    (ContextFreeGrammar.Produces.single h2)).trans (ContextFreeGrammar.Produces.single h3)

lemma eq_of_reachable_terminal {w : List Word} (h : Reachable (w.map Symbol.terminal)) :
    ∃ f, w = [Word.noun f, Word.verb f] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp [Reachable] at h
  obtain ⟨f, rfl, rfl⟩ := h
  exact ⟨f, rfl⟩

/-- Every word of the language is a two-word agreeing clause `[noun f, verb f]`. -/
theorem mem_language_iff (w : List Word) :
    w ∈ grammar.language ↔ ∃ f, w = [Word.noun f, Word.verb f] := by
  constructor
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff] at hw
    exact eq_of_reachable_terminal (reachable_of_derives hw)
  · rintro ⟨f, rfl⟩
    exact mem_language_of_features f

theorem features_eq_of_agrees {a b : Features} (h : agrees a b) : a = b := by
  cases a; cases b
  obtain ⟨h1, h2⟩ := h
  simp_all

/-- A two-word clause is generated exactly when its features agree. -/
theorem mem_language_iff_agrees (a b : Features) :
    [Word.noun a, Word.verb b] ∈ grammar.language ↔ agrees a b := by
  rw [mem_language_iff]
  constructor
  · rintro ⟨f, h⟩
    simp only [List.cons.injEq, Word.noun.injEq, Word.verb.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    exact agrees_refl _
  · intro h
    exact ⟨a, by rw [features_eq_of_agrees h]⟩

/-- The typed parser and the grammar agree: parsing succeeds exactly on the
grammar's language. -/
theorem parseClause_isSome_iff_mem_language (subject : Noun) (verb : Verb) :
    (parseClause subject verb).isSome ↔
      [Word.noun subject.features, Word.verb verb.features] ∈ grammar.language := by
  rw [mem_language_iff_agrees]
  by_cases h : agrees subject.features verb.features
  · simp [parseClause, h]
  · simp [parseClause, h]

end HummblFormalization.Linguistics.AgreementGrammar
