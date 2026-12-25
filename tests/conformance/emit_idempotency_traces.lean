import HummblFormalization.IdempotencyExhibit

/-!
Reference traces for at-most-once delivery (test-only).

Runs the admitted `HummblFormalization.IdempotencyExhibit` definitions and
prints JSON to stdout. Consumed by `tests/test_idempotency_traces.py` and
copied into repositories whose code handles repeated deliveries.

Init-only. No `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace IdempotencyTraceEmitter

open HummblFormalization.IdempotencyExhibit

private def jsonList (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def jsonNats (xs : List Nat) : String :=
  jsonList (xs.map toString)

private def jsonBools (xs : List Bool) : String :=
  jsonList (xs.map fun b => if b then "true" else "false")

/-- What the model says after each delivery: duplicate flag and applied count. -/
private def runTrace : DedupState → List Nat → List (Bool × Nat)
  | _, [] => []
  | st, id :: rest =>
    let out := applyId st id
    (out.wasDuplicate, out.nextState.appliedCount) :: runTrace out.nextState rest

private def traceObj (name : String) (ids : List Nat) : String :=
  let steps := runTrace initState ids
  "{\"id\":\"" ++ name ++ "\",\"deliveries\":" ++ jsonNats ids ++
    ",\"duplicate\":" ++ jsonBools (steps.map Prod.fst) ++
    ",\"applied_after\":" ++ jsonNats (steps.map Prod.snd) ++
    ",\"seen\":" ++ jsonNats (runIds ids initState).seen ++ "}"

/-- Every sequence of the given length over `keys`. -/
private def sequences (keys : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (sequences keys n).flatMap fun s => keys.map fun k => s ++ [k]

private def exhaustive : List String :=
  (sequences [0, 1, 2] 4).map fun s =>
    traceObj ("all_" ++ String.join (s.map toString)) s

private def named : List String :=
  [ traceObj "one_key_ten_times" (replicateId 10 0),
    traceObj "ten_keys_once" (List.range 10),
    traceObj "ten_keys_twice" (List.range 10 ++ List.range 10),
    traceObj "ten_keys_then_reversed" (List.range 10 ++ (List.range 10).reverse) ]

def main : IO Unit :=
  IO.println ("{\"traces\":" ++ jsonList (exhaustive ++ named) ++ "}")

end IdempotencyTraceEmitter

def main : IO Unit := IdempotencyTraceEmitter.main
