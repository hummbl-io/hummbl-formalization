import Init

/-!
# Base120 family bonding: the canonical order and the transition rules

The operator fixed the canonical family order on 2026-10-18: **P, IN, CO, DE, RE, SY**, with
CO and DE allowed to follow each other in both directions. Three HUMMBL sources say which family
may follow which:

* **(A)** `base120lang` `FAMILY_COMPATIBILITY` (`base120/base120lang/ast_nodes.py`, as changed by
  base120#75): every later family in the canonical order may follow, plus the one back-edge
  DE → CO. SY is terminal. Before base120#75 it was the strict chain P < IN < DE < CO < RE < SY.
* **(B)** A closed loop of six agents. The canonical loop is P → IN → CO → DE → RE → SY → P. The
  Hexad explainer seed (`hummbl-media-hexad-v001`) used the older P → IN → DE → CO → RE → SY → P.
* **(C)** `hummbl-lattice` `CompositionMatrix`: a 6×6 grid over four states, all `undefined` by default.

**Results.**
* Rule A is the canonical order plus exactly the back-edge DE → CO, so CO ↔ DE is its only
  two-cycle and it is not transitive.
* base120#75 added exactly one edge, CO → DE, and removed none.
* Both loops disagree with rule A on exactly one edge, **SY → P**. Under the pre-#75 rule the
  canonical loop also broke on CO → DE, which is why base120#75 was needed.
* Rule C admits nothing until it is populated.

Drafted by a claude-code-dispatched worker (DeepSeek-V4-Pro); proofs rewritten by claude-code
for an Init-only build (kernel `decide`, no `native_decide`). No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Base120.Bonding

-------------------------------------------------------------------------------
-- Families
-------------------------------------------------------------------------------

inductive Family where
  | P  | IN | CO | DE | RE | SY
  deriving DecidableEq, Repr

namespace Family

/-- Position in the canonical order P, IN, CO, DE, RE, SY. -/
def rank : Family → Nat
  | .P  => 0
  | .IN => 1
  | .CO => 2
  | .DE => 3
  | .RE => 4
  | .SY => 5

/-- Position in the order base120lang used before base120#75: P, IN, DE, CO, RE, SY. -/
def legacyRank : Family → Nat
  | .P  => 0
  | .IN => 1
  | .DE => 2
  | .CO => 3
  | .RE => 4
  | .SY => 5

/-- Successor around the canonical loop. -/
def next : Family → Family
  | .P  => .IN
  | .IN => .CO
  | .CO => .DE
  | .DE => .RE
  | .RE => .SY
  | .SY => .P

/-- Successor around the Hexad explainer's loop, which put DE before CO. -/
def hexadNext : Family → Family
  | .P  => .IN
  | .IN => .DE
  | .DE => .CO
  | .CO => .RE
  | .RE => .SY
  | .SY => .P

def all : List Family := [.P, .IN, .CO, .DE, .RE, .SY]

end Family

-------------------------------------------------------------------------------
-- Rule A: langOK, transcribed from FAMILY_COMPATIBILITY (base120#75)
-------------------------------------------------------------------------------

def successors : Family → List Family
  | .P  => [.IN, .CO, .DE, .RE, .SY]
  | .IN => [.CO, .DE, .RE, .SY]
  | .CO => [.DE, .RE, .SY]
  | .DE => [.CO, .RE, .SY]
  | .RE => [.SY]
  | .SY => []

def langOK (a b : Family) : Bool := (successors a).contains b

/-- Rule A before base120#75: a strict chain in the legacy order. -/
def legacyOK (a b : Family) : Bool := a.legacyRank < b.legacyRank

-------------------------------------------------------------------------------
-- Rule B: the two loops (cyclic successor)
-------------------------------------------------------------------------------

def loopOK (a b : Family) : Bool := a.next == b

def hexadOK (a b : Family) : Bool := a.hexadNext == b

-------------------------------------------------------------------------------
-- Rule C: default matrix (all undefined)
-------------------------------------------------------------------------------

inductive State where
  | undefined | admissible | inadmissible | deprecated
  deriving DecidableEq, Repr

def defaultMatrix : Family → Family → State := fun _ _ => .undefined

-------------------------------------------------------------------------------

/-- All ordered pairs satisfying a Boolean rule. -/
def pairsWhere (r : Family → Family → Bool) : List (Family × Family) :=
  Family.all.flatMap fun a => (Family.all.filter fun b => r a b).map fun b => (a, b)

/-! ## Rule A: the canonical order plus one back-edge -/

theorem langOK_irreflexive (a : Family) : langOK a a = false := by
  cases a <;> decide

theorem langOK_SY_terminal (b : Family) : langOK .SY b = false := by
  cases b <;> decide

theorem langOK_P_initial (a : Family) : langOK a .P = false := by
  cases a <;> decide

/-- Rule A is exactly "later in the canonical order", plus DE → CO. -/
theorem langOK_eq_rank_or_DE_CO (a b : Family) :
    langOK a b = (decide (a.rank < b.rank) || (a == .DE && b == .CO)) := by
  cases a <;> cases b <;> decide

/-- CO ↔ DE is the only two-cycle. -/
theorem two_cycles :
    pairsWhere (fun a b => langOK a b && langOK b a) = [(.CO, .DE), (.DE, .CO)] := by
  decide

/-- So rule A is not transitive: CO → DE → CO, but not CO → CO. -/
theorem langOK_not_transitive :
    langOK .CO .DE = true ∧ langOK .DE .CO = true ∧ langOK .CO .CO = false := by
  decide

theorem lang_admits_16 : (pairsWhere langOK).length = 16 := by decide

/-! ## What base120#75 changed -/

theorem legacy_admits_15 : (pairsWhere legacyOK).length = 15 := by decide

/-- base120#75 added exactly one edge, CO → DE. -/
theorem lang_minus_legacy : pairsWhere (fun a b => langOK a b && !legacyOK a b) = [(.CO, .DE)] := by
  decide

/-- ... and removed none. -/
theorem legacy_minus_lang : pairsWhere (fun a b => legacyOK a b && !langOK a b) = [] := by
  decide

/-! ## The loops against rule A -/

theorem loop_admits_6 : (pairsWhere loopOK).length = 6 := by decide

/-- Every canonical-loop edge except `SY → P` is admissible under rule A. -/
theorem loop_edge_lang_ok (a : Family) (h : a ≠ .SY) : langOK a a.next = true := by
  revert h; cases a <;> decide

/-- The canonical loop and rule A disagree on exactly `SY → P`. -/
theorem loop_minus_lang : pairsWhere (fun a b => loopOK a b && !langOK a b) = [(.SY, .P)] := by
  decide

/-- So does the Hexad's older loop, now that DE → CO and CO → RE are both admissible. -/
theorem hexad_minus_lang : pairsWhere (fun a b => hexadOK a b && !langOK a b) = [(.SY, .P)] := by
  decide

/-- Under the pre-#75 rule the canonical loop also broke on CO → DE. -/
theorem loop_minus_legacy :
    pairsWhere (fun a b => loopOK a b && !legacyOK a b) = [(.CO, .DE), (.SY, .P)] := by
  decide

/-- The default lattice matrix admits no pair: it decides nothing until populated. -/
theorem default_admits_0 :
    (pairsWhere fun a b => defaultMatrix a b == .admissible).length = 0 := by decide

end HummblFormalization.Base120.Bonding
