import HummblFormalization.SeedLab

namespace HummblFormalization.SeedLab.Codec

inductive Rule where
  | plain | pair | left3 | right3
  deriving DecidableEq, Repr

inductive Code where
  | leaf | branch (l r : Code) | pair | left3 | right3
  deriving DecidableEq, Repr

def expand : Code → Shape
  | .leaf => .leaf
  | .branch l r => .node (expand l) (expand r)
  | .pair => .node .leaf .leaf
  | .left3 => .node (.node .leaf .leaf) .leaf
  | .right3 => .node .leaf (.node .leaf .leaf)

def join : Rule → Code → Code → Code
  | .pair, .leaf, .leaf => .pair
  | .left3, .branch .leaf .leaf, .leaf => .left3
  | .right3, .leaf, .branch .leaf .leaf => .right3
  | _, l, r => .branch l r

theorem expand_join (p : Rule) (l r : Code) :
    expand (join p l r) = .node (expand l) (expand r) := by
  unfold join
  split <;> rfl

def compress (p : Rule) : Shape → Code
  | .leaf => .leaf
  | .node l r => join p (compress p l) (compress p r)

theorem expand_compress (p : Rule) (s : Shape) : expand (compress p s) = s := by
  induction s with
  | leaf => rfl
  | node l r il ir => simp only [compress, expand_join, il, ir]

def encode (p : Rule) (t : Tree) : Code × List Nat :=
  (compress p (shapeOf t), flatten t)

def decode (wire : Code × List Nat) : Option Tree :=
  let s := expand wire.1
  if wire.2.length = shapeLeaves s then unpackShape s wire.2 else none

theorem roundTrip (p : Rule) (t : Tree) : decode (encode p t) = some t := by
  simp only [decode, encode, expand_compress, flatten_length, ite_true]
  exact unpackShape_shapeOf t

theorem malformed (c : Code) (xs : List Nat) (h : xs.length ≠ shapeLeaves (expand c)) :
    decode (c, xs) = none := by simp [decode, h]

/-- One ASCII byte per shape constructor, in preorder. -/
def tokens : Code → String
  | .leaf => "L"
  | .branch l r => "B" ++ tokens l ++ tokens r
  | .pair => "P"
  | .left3 => "A"
  | .right3 => "R"

end HummblFormalization.SeedLab.Codec
