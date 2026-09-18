# Wolfram / Lean 4 / Python bridge (design note)

This is an **architecture sketch**, not a verification gate and not a
proof receipt. CI does not run it. `lake exe hummbl_formalization`
does not audit it. Success of the script is not admission of any
HUMMBL thesis.

## Intent

Separate heuristic symbolic computation (an oracle) from kernel
checking (Lean 4). Python is only a translator. The oracle may
propose an identity; Lean accepts or rejects it.

```mermaid
flowchart TD
    subgraph Orchestration Layer
        Python[Python orchestrator]
    end

    subgraph The Heuristic Oracle
        WA[Wolfram Engine / SymPy]
    end

    subgraph The Mechanical Verifier
        Lean[Lean 4]
    end

    Python -- "1. Query" --> WA
    WA -- "2. Symbolic result" --> Python
    Python -- "3. Translate to Lean" --> Lean
    Lean -- "4. Elaborated or rejected" --> Python
```

## PoC script

`scripts/poc_oracle_bridge.py` uses SymPy as a stand-in for Wolfram
(no local Wolfram license required). It writes generated Lean under
`research/wolfram-bridge/generated/` (gitignored) so it cannot enter
the library glob, then runs `lake env lean` on that file.

The identity it checks is integer distributivity:

```lean
theorem oracle_bridge_verification (x y : Int) :
    2 * (x + y) = 2 * x + 2 * y := by
  omega
```

That is a linear-arithmetic fact, not a Base120 axiom, not an SY
feedback loop, and not a HUMMBL governance theorem.

Requires: Python 3, `sympy`, and the repo toolchain (`elan` / `lake`).
The script does not `pip install` on its own. Missing `sympy` is a
skipped PoC, not a formalization failure.

## What would make this a real gate later

- Repo-relative paths (already)
- Non-tautological statements generated from an oracle (partially:
  left-hand side stays unexpanded)
- Generated files kept out of `HummblFormalization/` (already)
- A frozen admitted statement, Init-only or Mathlib policy, and CI
  only if the team explicitly wants an oracle job
