import HummblFormalization.PositionalNumeralExhibit

/-!
Reference vectors for base-120 numerals (test-only).

Runs the admitted `HummblFormalization.PositionalNumeralExhibit` definitions and
prints JSON to stdout. Consumed by `tests/test_numeral_traces.py` and by the
language ports in `hummbl-io/hummbl-crosswalk`. Every number is below 2^31, so
ports with fixed-width integers can run all of it.

Init-only. No `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace NumeralTraceEmitter

open HummblFormalization.PositionalNumeralExhibit

/-- The exhibit's parameter for base 120 (it stores the base minus 2). -/
private def b : Nat := 118

private def limit : Nat := 2 ^ 31

private def jsonList (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def jsonNats (xs : List Nat) : String :=
  jsonList (xs.map toString)

private def roundtripObj (n : Nat) : String :=
  "{\"n\":" ++ toString n ++ ",\"digits\":" ++ jsonNats (digits b n) ++ "}"

private def opObj (op : Nat → List Nat → List Nat → List Nat) (x y : Nat) : String :=
  let xs := digits b x
  let ys := digits b y
  "{\"a\":" ++ jsonNats xs ++ ",\"b\":" ++ jsonNats ys ++ ",\"result\":" ++ jsonNats (op b xs ys) ++ "}"

/-- 0 to 121, then every power of 120 and of 2 with its neighbours. -/
private def numbers : List Nat :=
  let near := fun p : Nat => [p - 1, p, p + 1]
  let powers := [120 ^ 2, 120 ^ 3, 120 ^ 4].flatMap near ++
    ((List.range' 7 24).map fun k => 2 ^ k).flatMap near
  List.range 122 ++ (powers ++ [1234567, limit - 1]).filter fun n => 121 < n && n < limit

private def operands : List Nat :=
  [0, 1, 2, 59, 60, 61, 119, 120, 121, 7199, 14399, 14400, 14401, 1234567, 207359999]

private def pairs (op : Nat → Nat → Nat) : List (Nat × Nat) :=
  (operands.flatMap fun x => operands.map fun y => (x, y)).filter fun (x, y) => op x y < limit

def main : IO Unit :=
  IO.println ("{\"roundtrip\":" ++ jsonList (numbers.map roundtripObj) ++
    ",\"add\":" ++ jsonList ((pairs (· + ·)).map fun (x, y) => opObj add x y) ++
    ",\"mul\":" ++ jsonList ((pairs (· * ·)).map fun (x, y) => opObj mul x y) ++ "}")

end NumeralTraceEmitter

def main : IO Unit := NumeralTraceEmitter.main
