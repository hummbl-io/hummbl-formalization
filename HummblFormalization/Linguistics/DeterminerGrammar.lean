import HummblFormalization.Linguistics.AgreementGrammar

/-!
# A determiner grammar (context-free)

Extends the agreement grammar with determiners. Determiners carry a `Number`
feature that must match the noun's number; the verb still agrees with the noun
via the `agrees` relation.

Terminals: `det n` (n : `Number`), `noun f`, `verb f` (f : `Features`).
Rules:

* `S  →  NP f   VP f`       (one for each f)
* `NP f →  det f.number , noun f`
* `VP f →  verb f`

Main results:

1. `mem_language_iff` — language characterization: w ∈ language iff w has the
   three-terminal form `[det f.number, noun f, verb f]` for some f.
2. `mem_language_iff_agrees` — `[det n, noun a, verb b] ∈ language` iff
   `n = a.number` and `agrees a b`.
3. `parseDetClause` — a typed parser returning `Option` and the equivalence
   `parseDetClause_isSome_iff_mem_language`.
-/

namespace HummblFormalization.Linguistics.DeterminerGrammar

open HummblFormalization.Linguistics

/-- Terminal symbols: a word token tagged with its category and features. -/
inductive Word where
  | det  : Number → Word
  | noun : Features → Word
  | verb : Features → Word
  deriving DecidableEq

/-- Nonterminal symbols. -/
inductive NT where
  | s  : NT
  | np : Features → NT
  | vp : Features → NT
  deriving DecidableEq

abbrev Sym := Symbol Word NT

def sRule (f : Features) : ContextFreeRule Word NT :=
  ⟨.s, [.nonterminal (.np f), .nonterminal (.vp f)]⟩

def npRule (f : Features) : ContextFreeRule Word NT :=
  ⟨.np f, [.terminal (.det f.number), .terminal (.noun f)]⟩

def vpRule (f : Features) : ContextFreeRule Word NT :=
  ⟨.vp f, [.terminal (.verb f)]⟩

def rules : Finset (ContextFreeRule Word NT) :=
  Finset.univ.image sRule ∪ Finset.univ.image npRule ∪ Finset.univ.image vpRule

/-- The determiner grammar. -/
abbrev grammar : ContextFreeGrammar Word := ⟨NT, .s, rules⟩

lemma mem_rules {r : ContextFreeRule Word NT} :
    r ∈ rules ↔ (∃ f, sRule f = r) ∨ (∃ f, npRule f = r) ∨ (∃ f, vpRule f = r) := by
  simp [rules]

/-! ## Single-step / pair / triple inversion -/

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

lemma rewrites_triple {r : ContextFreeRule Word NT} {x y z : Sym} {v : List Sym}
    (h : r.Rewrites [x, y, z] v) :
    (x = .nonterminal r.input ∧ v = r.output ++ [y, z]) ∨
      (y = .nonterminal r.input ∧ v = x :: (r.output ++ [z])) ∨
      (z = .nonterminal r.input ∧ v = x :: y :: r.output) := by
  cases h with
  | head s => exact Or.inl ⟨rfl, rfl⟩
  | cons _ h =>
      rcases rewrites_pair h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, by rw [h2]⟩)
      · exact Or.inr (Or.inr ⟨h1, by rw [h2]⟩)
/-! ## The reachable sentential forms -/

/-- Every sentential form the grammar can derive from `S` has one of these shapes. -/
def Reachable (u : List Sym) : Prop :=
  u = [.nonterminal .s] ∨
    ∃ f, u = [.nonterminal (.np f), .nonterminal (.vp f)] ∨
      u = [.terminal (.det f.number), .terminal (.noun f), .nonterminal (.vp f)] ∨
      u = [.nonterminal (.np f), .terminal (.verb f)] ∨
      u = [.terminal (.det f.number), .terminal (.noun f), .terminal (.verb f)]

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
        simp [sRule, npRule, vpRule] at h1 <;> subst h1 <;>
        exact Or.inr ⟨f, by simp [npRule, vpRule]⟩)
    | (rcases rewrites_triple hrw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp [sRule, npRule, vpRule] at h1 <;> subst h1 <;>
        exact Or.inr ⟨f, by simp [vpRule]⟩)
lemma reachable_of_derives {v : List Sym} (h : grammar.Derives [.nonterminal .s] v) :
    Reachable v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih => exact reachable_produces ih hstep

/-! ## The language -/

theorem mem_language_of_features (f : Features) :
    [Word.det f.number, Word.noun f, Word.verb f] ∈ grammar.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have h1 : grammar.Produces [.nonterminal .s]
      [.nonterminal (.np f), .nonterminal (.vp f)] :=
    ⟨sRule f, mem_rules.mpr (Or.inl ⟨f, rfl⟩), by
      simpa [sRule] using ContextFreeRule.Rewrites.head (r := sRule f) []⟩
  have h2 : grammar.Produces [.nonterminal (.np f), .nonterminal (.vp f)]
      [.terminal (.det f.number), .terminal (.noun f), .nonterminal (.vp f)] :=
    ⟨npRule f, mem_rules.mpr (Or.inr (Or.inl ⟨f, rfl⟩)), by
      simpa [npRule] using
        ContextFreeRule.Rewrites.head (r := npRule f) [.nonterminal (.vp f)]⟩
  have h3 : grammar.Produces [.terminal (.det f.number), .terminal (.noun f), .nonterminal (.vp f)]
      [.terminal (.det f.number), .terminal (.noun f), .terminal (.verb f)] :=
    ⟨vpRule f, mem_rules.mpr (Or.inr (Or.inr ⟨f, rfl⟩)), by
      simpa [vpRule] using
        ContextFreeRule.Rewrites.cons (.terminal (.det f.number))
          (ContextFreeRule.Rewrites.cons (.terminal (.noun f))
            (ContextFreeRule.Rewrites.head (r := vpRule f) []))⟩
  exact ((ContextFreeGrammar.Produces.single h1).trans
    (ContextFreeGrammar.Produces.single h2)).trans (ContextFreeGrammar.Produces.single h3)

lemma eq_of_reachable_terminal {w : List Word} (h : Reachable (w.map Symbol.terminal)) :
    ∃ f, w = [Word.det f.number, Word.noun f, Word.verb f] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp [Reachable] at h
  obtain ⟨f, rfl, rfl, rfl⟩ := h
  exact ⟨f, rfl⟩

/-- Every word of the language is of the form `[det f.number, noun f, verb f]`. -/
theorem mem_language_iff (w : List Word) :
    w ∈ grammar.language ↔ ∃ f, w = [Word.det f.number, Word.noun f, Word.verb f] := by
  constructor
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff] at hw
    exact eq_of_reachable_terminal (reachable_of_derives hw)
  · rintro ⟨f, rfl⟩
    exact mem_language_of_features f

/-- `[det n, noun a, verb b]` is in the language iff `n = a.number` and `agrees a b`. -/
theorem mem_language_iff_agrees (n : Number) (a b : Features) :
    [Word.det n, Word.noun a, Word.verb b] ∈ grammar.language ↔ n = a.number ∧ agrees a b := by
  rw [mem_language_iff]
  constructor
  · rintro ⟨f, h⟩
    simp only [List.cons.injEq, Word.det.injEq, Word.noun.injEq, Word.verb.injEq, and_true] at h
    obtain ⟨hn, ha, hb⟩ := h
    subst hn ha hb
    exact ⟨rfl, agrees_refl _⟩
  · rintro ⟨hn, hag⟩
    have ha_eq_b : a = b := AgreementGrammar.features_eq_of_agrees hag
    subst hn ha_eq_b
    exact ⟨_, rfl⟩

/-- A typed parser for a three-word determiner clause. -/
def parseDetClause (determinerNumber : Number) (subject : Noun) (verb : Verb) :
    Option (Tree Category.sentence) :=
  if determinerNumber = subject.features.number ∧ agrees subject.features verb.features then
    some (.clause (.noun subject) (.verb verb))
  else
    none

theorem parseDetClause_isSome_iff_mem_language (determinerNumber : Number)
    (subject : Noun) (verb : Verb) :
    (parseDetClause determinerNumber subject verb).isSome ↔
      [Word.det determinerNumber,
      Word.noun subject.features, Word.verb verb.features] ∈ grammar.language := by
  rw [mem_language_iff_agrees]
  by_cases hdet : determinerNumber = subject.features.number
  · by_cases hag : agrees subject.features verb.features
    · simp [parseDetClause, hdet, hag]
    · simp [parseDetClause, hag]
  · simp [parseDetClause, hdet]

end HummblFormalization.Linguistics.DeterminerGrammar
