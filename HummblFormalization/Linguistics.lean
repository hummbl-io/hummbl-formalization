/-
# Finite feature agreement

A small typed linguistics pilot. Syntax is represented by an indexed tree,
so a sentence cannot be built from an arbitrary pair of objects. The parser
accepts a noun and verb exactly when number and person features agree.
Empirical language claims remain outside this file; these theorems describe
the explicit feature model only.
-/

import Init

namespace HummblFormalization.Linguistics

inductive Number where
  | singular
  | plural
  deriving DecidableEq, Repr

inductive Person where
  | first
  | second
  | third
  deriving DecidableEq, Repr

structure Features where
  number : Number
  person : Person
  deriving DecidableEq, Repr

def agrees (subject verb : Features) : Prop :=
  subject.number = verb.number ∧ subject.person = verb.person

instance agreesDecidable (subject verb : Features) : Decidable (agrees subject verb) := by
  unfold agrees
  infer_instance

theorem agrees_refl (f : Features) : agrees f f :=
  ⟨rfl, rfl⟩

theorem agrees_symm {subject verb : Features} (h : agrees subject verb) :
    agrees verb subject :=
  ⟨h.1.symm, h.2.symm⟩

structure Noun where
  form : String
  features : Features
  deriving Repr

structure Verb where
  form : String
  features : Features
  deriving Repr

inductive Category where
  | np
  | vp
  | sentence
  deriving DecidableEq, Repr

inductive Tree : Category → Type where
  | noun : Noun → Tree .np
  | verb : Verb → Tree .vp
  | clause : Tree .np → Tree .vp → Tree .sentence
  deriving Repr

def parseClause (subject : Noun) (verb : Verb) : Option (Tree .sentence) :=
  if agrees subject.features verb.features then
    some (.clause (.noun subject) (.verb verb))
  else
    none

theorem parseClause_agreement (subject : Noun) (verb : Verb)
    (h : agrees subject.features verb.features) :
    parseClause subject verb = some (.clause (.noun subject) (.verb verb)) := by
  simp [parseClause, h]

theorem parseClause_rejects_disagreement (subject : Noun) (verb : Verb)
    (h : ¬ agrees subject.features verb.features) :
    parseClause subject verb = none := by
  simp [parseClause, h]

theorem parseClause_sound (subject : Noun) (verb : Verb)
    {tree : Tree .sentence}
    (h : parseClause subject verb = some tree) :
    tree = .clause (.noun subject) (.verb verb) ∧
      agrees subject.features verb.features := by
  by_cases ha : agrees subject.features verb.features
  · have ht : (Tree.clause (Tree.noun subject) (Tree.verb verb)) = tree := by
      simpa [parseClause, ha] using h
    exact ⟨ht.symm, ha⟩
  · simp [parseClause, ha] at h

end HummblFormalization.Linguistics
