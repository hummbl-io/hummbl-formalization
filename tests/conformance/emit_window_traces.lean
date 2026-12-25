import HummblFormalization.WindowExhibit

/-!
Reference traces for time windows (test-only).

Runs the admitted `HummblFormalization.WindowExhibit` definitions and prints
JSON to stdout. Consumed by `tests/test_window_traces.py` and copied into
repositories that assign events to windows.

Init-only. No `sorry`, `axiom`, `partial`, `unsafe`, or `native_decide`.
-/

namespace WindowTraceEmitter

open HummblFormalization.WindowExhibit

private def jsonList (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

/-- One query: each window that holds an event, as `[start, count]`. -/
private def traceObj (size slide : Nat) (ts : List Nat) : String :=
  let windows := (occupied size slide ts).map fun k =>
    jsonList [toString (k * slide), toString (countIn size slide k ts)]
  "{\"size\":" ++ toString size ++ ",\"slide\":" ++ toString slide ++
    ",\"times\":" ++ jsonList (ts.map toString) ++ ",\"windows\":" ++ jsonList windows ++ "}"

/-- Every one or two event times up to 6. -/
private def timeLists : List (List Nat) :=
  let times := List.range 7
  times.map (fun a => [a]) ++ times.flatMap fun a => times.map fun b => [a, b]

/-- Every size up to 4 with every slide up to that size. -/
private def shapes : List (Nat × Nat) :=
  (List.range' 1 4).flatMap fun size => (List.range' 1 size).map fun slide => (size, slide)

private def named : List String :=
  [ traceObj 60 60 [75],
    traceObj 60 30 [75],
    traceObj 60 10 [600],
    traceObj 60 30 [15, 40, 75],
    traceObj 60 7 [130, 61, 400] ]

def main : IO Unit :=
  IO.println ("{\"traces\":" ++
    jsonList ((shapes.flatMap fun (size, slide) => timeLists.map (traceObj size slide)) ++ named) ++ "}")

end WindowTraceEmitter

def main : IO Unit := WindowTraceEmitter.main
