# hummbl-formalization

HUMMBL's [Lean 4](https://lean-lang.org/) repository.

**Primary mission: Make HUMMBL checkable in Lean 4.**

This repository exists so HUMMBL ideas can be written as typed objects
and then proved, refuted, or left explicitly open. Lean 4 is the medium.
HUMMBL is the subject — all of it, not one paper and not governance
invariants. Named sources may appear as modules; they are not the mission.

Canonical statement: [MISSION.md](MISSION.md).

## Current library

Lake package `hummbl_formalization` (v0.1.0). Toolchain pin:
`leanprover/lean4:v4.34.1`. Mathlib revision is in `lake-manifest.json`.

| Module | What it contains | What it is not |
|---|---|---|
| `HummblFormalization.Basic` | McShea-style predicates; pairwise-plasticity lemma; definitional unpacking | McShea's empirical criterion; harness measurements |
| `HummblFormalization.AshbyWissnerGross` | A simple regulation lemma, plus log-monotonicity facts used as path-entropy stand-ins | Ashby–Wissner-Gross duality, causal entropic force, or governance-as-necessity |
| `HummblFormalization.SeedLab` | Tree compose/decompose, flattening collision, exact-reconstruction refutation, three distinct repairs | HUMMBL Composition/Decomposition in full; a shared `World` carrier |
| `HummblFormalization.Transformations` | Letters C,D,P,I,R,S with typed `apply?`; C-after-D on a node; hook non-commutativity | HUMMBL Transformation algebra; `World → World` |
| `HummblFormalization.FieldCarrier` | Finite grid overlay; mismatch is `none`; Gyre exhibit only | Systems in full; Navier–Stokes; Riemann; `World`; Gyre-as-proof |
| `HummblFormalization.Base120` | 120 Init-only two-constructor stubs (`P`, `IN`, `CO`, `DE`, `RE`, `SY`); `base ≠ transformed` | Named-heuristic content; Algebra of Thought; a `World` carrier |

Module headers in the `.lean` files are the scope of record for those
proofs. Read them before citing a theorem as HUMMBL doctrine.

`lake exe hummbl_formalization` prints a banner. It is not a `sorry`
audit and not a verification receipt. Init-only check:
`lake build HummblFormalization.SeedLab HummblFormalization.Base120` and
`python scripts/seed_lab/admit.py`. Pins: [research/PINS.md](research/PINS.md).
The Wolfram/SymPy script is a design note, not a gate.

## Intended uses

- Formalize HUMMBL objects with typed interfaces and machine-checked lemmas
- Keep an honest split between verified core and open frontier
- Host bounded experiments (see [issue #5](https://github.com/hummbl-io/hummbl-formalization/issues/5) and [research/seed-lab/](research/seed-lab/)) without treating planned work as existing science

Nothing here is a public claim that a HUMMBL thesis is fully formalized.

## Building

Install [elan](https://github.com/leanprover/elan). Use the pin in
`lean-toolchain` (`leanprover/lean4:v4.34.1`). Do not substitute
whatever `stable` currently resolves to.

```bash
lake build
lake exe hummbl_formalization   # banner only
```

Init-only (no Mathlib):

```bash
lake build HummblFormalization.SeedLab HummblFormalization.Base120
python scripts/seed_lab/admit.py
```

The first build fetches Mathlib and can take a long time. Reuse `.lake`
afterward.

## License

Proprietary — all rights reserved. See [LICENSE](LICENSE).

## Logic and linguistics pilots

`HummblFormalization.Logic` defines a small propositional proof system and
proves soundness against Boolean valuation semantics. `HummblFormalization.Linguistics`
uses indexed syntax trees and finite number/person features to prove parser
soundness for a subject--verb agreement fragment. These are typed pilots;
empirical language claims still require explicit data and evidence.
