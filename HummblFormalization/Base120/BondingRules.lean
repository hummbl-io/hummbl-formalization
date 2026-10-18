import Init

/-!
# Base120 family bonding: three conflicting transition rules

Three HUMMBL sources say which Base120 family may follow which:

* **(A)** `base120lang` `FAMILY_COMPATIBILITY` (`base120/base120lang/ast_nodes.py`): a strict chain
  P < IN < DE < CO < RE < SY. Any later family may follow, and SY is terminal.
* **(B)** The Hexad: six agents in a closed loop, P → IN → DE → CO → RE → SY → P
  (`hummbl-media-hexad-v001` explainer seed; source `agents/{perspect,…,systema}.md`).
* **(C)** `hummbl-lattice` `CompositionMatrix`: a 6×6 grid over four states, all `undefined` by default.

**Result:** A and B disagree on exactly one edge, **SY → P**. C admits nothing until it is populated.
This is the operator decision blocking how families, and HUMMBL Memory Palace rooms, connect.

Drafted by a claude-code-dispatched worker (DeepSeek-V4-Pro); proofs rewritten by claude-code
for an Init-only build (kernel `decide`, no `native_decide`). No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Base120.Bonding

-------------------------------------------------------------------------------
-- Families
-------------------------------------------------------------------------------

inductive Family where
  | P  | IN | DE | CO | RE | SY
  deriving DecidableEq, Repr

namespace Family

def rank : Family → Nat
  | .P  => 0
  | .IN => 1
  | .DE => 2
  | .CO => 3
  | .RE => 4
  | .SY => 5

def next : Family → Family
  | .P  => .IN
  | .IN => .DE
  | .DE => .CO
  | .CO => .RE
  | .RE => .SY
  | .SY => .P

def all : List Family := [.P, .IN, .DE, .CO, .RE, .SY]

end Family

-------------------------------------------------------------------------------
-- Rule A: dagOK (strict chain, rank a < rank b)
-------------------------------------------------------------------------------

def dagOK (a b : Family) : Bool := a.rank < b.rank

-------------------------------------------------------------------------------
-- Rule B: loopOK (cyclic successor)
-------------------------------------------------------------------------------

def loopOK (a b : Family) : Bool := a.next == b

-------------------------------------------------------------------------------
-- Rule C: default matrix (all undefined)
-------------------------------------------------------------------------------

inductive State where
  | undefined | admissible | inadmissible | deprecated
  deriving DecidableEq, Repr

def defaultMatrix : Family → Family → State := fun _ _ => .undefined

-------------------------------------------------------------------------------

/-! ## Rule A is a strict order with SY terminal -/

theorem dagOK_irreflexive (a : Family) : dagOK a a = false := by
  cases a <;> decide

theorem dagOK_transitive (a b c : Family) (hab : dagOK a b = true) (hbc : dagOK b c = true) :
    dagOK a c = true := by
  revert hab hbc; cases a <;> cases b <;> cases c <;> decide

theorem dagOK_no_two_cycle (a b : Family) (h : dagOK a b = true) : dagOK b a = false := by
  revert h; cases a <;> cases b <;> decide

theorem dagOK_SY_terminal (b : Family) : dagOK .SY b = false := by
  cases b <;> decide

/-! ## The disagreement -/

/-- The Hexad allows `SY → P`, and base120lang forbids it. -/
theorem loop_allows_SY_P : loopOK .SY .P = true := by decide

theorem dag_forbids_SY_P : dagOK .SY .P = false := by decide

/-- Every other Hexad edge is admissible under base120lang. -/
theorem loop_edge_dag_ok (a : Family) (h : a ≠ .SY) : dagOK a a.next = true := by
  revert h; cases a <;> decide

/-! ## Counting ordered pairs over the six families -/

/-- All ordered pairs satisfying a Boolean rule. -/
def pairsWhere (r : Family → Family → Bool) : List (Family × Family) :=
  Family.all.flatMap fun a => (Family.all.filter fun b => r a b).map fun b => (a, b)

theorem dag_admits_15 : (pairsWhere dagOK).length = 15 := by decide

theorem loop_admits_6 : (pairsWhere loopOK).length = 6 := by decide

theorem both_admit_5 : (pairsWhere fun a b => dagOK a b && loopOK a b).length = 5 := by decide

/-- Exactly one Hexad edge is rejected by base120lang, and it is `SY → P`. -/
theorem loop_minus_dag : pairsWhere (fun a b => loopOK a b && !dagOK a b) = [(.SY, .P)] := by
  decide

/-- The default lattice matrix admits no pair: it decides nothing until populated. -/
theorem default_admits_0 :
    (pairsWhere fun a b => defaultMatrix a b == .admissible).length = 0 := by decide

end HummblFormalization.Base120.Bonding