# hummbl-formalization

HUMMBL's [Lean 4](https://lean-lang.org/) formalization repository.

**Primary mission: Make HUMMBL checkable in Lean 4.**

## What is `hummbl-formalization`?

This repository exists so HUMMBL ideas can be written as typed objects and then **proved, refuted, or left explicitly open**. Lean 4 is the medium; HUMMBL is the subject—all of it, not a single paper and not governance slogans. Named sources (McShea, Ashby, Wissner-Gross, Rittel–Webber, and others) appear as bounded modules; they are not the mission.

Canonical statement: [MISSION.md](MISSION.md).

Research preprints: follow verifiable agentic governance preprints and papers at [alphaXiv (`@reuben-bowlby`)](https://www.alphaxiv.org/@reuben-bowlby).

Nothing here is a public claim that a HUMMBL thesis is fully formalized or that sibling runtime packages are formally verified.

## Current Library

Lake package `hummbl_formalization` (`v0.1.0`). Toolchain pin: `leanprover/lean4:v4.34.1` ([lean-toolchain](lean-toolchain)). Dependency revisions (`mathlib` `v4.34.1`, `physlib` `v4.34.1`, `Foundation`) live in [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), and [research/PINS.md](research/PINS.md).

| Module | What it contains | What it is not |
|---|---|---|
| `HummblFormalization.Basic` | McShea-style predicates; pairwise-plasticity lemma; definitional unpacking | McShea's empirical criterion; harness measurements |
| `HummblFormalization.AshbyWissnerGross` | Simple regulation lemma + log-monotonicity stand-ins (Mathlib) | Ashby–Wissner-Gross duality, causal entropic force, or governance-as-necessity |
| `HummblFormalization.SeedLab` | Tree `compose`/`decompose`, flattening collision, exact-reconstruction refutation, three distinct repairs (Init-only) | HUMMBL Composition/Decomposition in full; a shared `World` carrier |
| `HummblFormalization.Transformations` | Letters `C, D, P, I, R, S` with typed `apply?`; `C`-after-`D` on a node; hook non-commutativity (Init-only) | HUMMBL Transformation algebra; `World → World` |
| `HummblFormalization.FieldCarrier` | Finite grid `overlay` & `strictOverlay`; mismatch is `none`; row-major vs. bag reconstruction; Gyre exhibit only (Init-only) | Systems in full; Navier–Stokes; Riemann; `World`; Gyre-as-proof |
| `HummblFormalization.CriticalLineExhibit` | Finite replay endpoint permutation invariance (`endpoint_perm`) for associative/commutative sums (Init-only) | Zeta zeros, infinite-series convergence, floating-point arithmetic, or Gyre's code |
| `HummblFormalization.InversionExhibit` | Parity-faithful reversible encoding vs. parity-forgetting `half` with no total left inverse on `Nat` (Init-only) | Algebra of Thought; IN1 heuristic content; matrix/Mathlib results |
| `HummblFormalization.Base120` | 120 Init-only two-constructor anchor stubs (`P`, `IN`, `CO`, `DE`, `RE`, `SY`); `base ≠ transformed` | Named-heuristic semantics; Algebra of Thought; a `World` carrier |
| `HummblFormalization.Base120.BondingRules` | Family order `P, IN, CO, DE, RE, SY` & transition reconciliation across `base120lang`, Hexad loop, and `hummbl-lattice` (Init-only) | Full Base120 composition semantics |
| `HummblFormalization.Tenable` | 10-property Rittel–Webber decagon coverage (`HeldUnder`/`Tenable`); open `TenAbleWitness` record (Init-only) | Empirical proof that a specific real-world problem is solved |
| `HummblFormalization.Logic` (`Logic/*`) | Propositional soundness, `MinimalLogic`, `IntuitionisticTheorems`, `PeirceUnderivable`, and `FoundationBridge` | Full formalization of HUMMBL reasoning logic |
| `HummblFormalization.Linguistics` (`Linguistics/*`) | Indexed syntax trees for agreement & determiner grammar fragments (`AgreementGrammar` imports Mathlib) | Empirical natural-language parsing claims |
| `HummblFormalization.Physics` (`Physics/*`) | `Dimensional`, `Kinematics`, and `KinematicsWithDim` via `Physlib` | General physics engine or fluid-dynamics proofs |

Module headers in the `.lean` files are the scope of record for those proofs. Read them before citing a theorem as HUMMBL doctrine.

## How Verification Works

Verification runs across local Lean elaboration, stdlib-only Python admission and docs-layout checks, and independent external-kernel replay (see the interactive diagram in [docs/architecture/verification-pipeline.html](docs/architecture/verification-pipeline.html)):

1. **Elaboration (`lake build`)**: Compiles Lean modules under the exact pinned compiler in [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.34.1`).
2. **Admission (`scripts/seed_lab/admit.py`)**: Strips comments and blocks forbidden tokens (`sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, `partial`, `unsafe`), verifies SHA-256 frozen statement hashes across 127 manifests (185 frozen statements across 7 core modules and 120 `Base120_*` stubs at `d403897d`), checks `bibliography_claim_id` entries in [research/claims-index.json](research/claims-index.json), runs negative self-tests, and checks live `#print axioms` output for importable core modules. The 120 Base120 stubs receive textual checks only.
3. **Repository checks** verify dependency pins, account for every Lean module, and compare license summaries with the license file. **Docs Layout (`scripts/docs-layout-check.py`)**: Enforces `hummbl.docs-layout.v1` and keeps [docs/README.md](docs/README.md) synced with document-class subdirectories.
4. **Independent External Kernels (`scripts/seed_lab/external_check.py`)**: Exports compiled `.olean` modules with `lean4export` to NDJSON and replays them through `leanchecker` and optional independent Rust checkers (`nanoda`, `sokonanoda`) alongside a SHA-256 pinned 230-test Lean Kernel Arena soundness corpus.

`lake exe hummbl_formalization` prints a banner only. It is **not** a `sorry` audit and **not** a verification receipt. `scripts/poc_oracle_bridge.py` is a design note, not a gate.

## Building & Quick Start

Install [elan](https://github.com/leanprover/elan) and use the exact pin in [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.34.1`). Do not substitute whatever `stable` currently resolves to. For full Windows/PowerShell setup and troubleshooting, see [docs/architecture/DEV_ONBOARDING.md](docs/architecture/DEV_ONBOARDING.md).

### Fast path (Init-only targets — skips compiling Mathlib)

```bash
lake build HummblFormalization.SeedLab HummblFormalization.Transformations HummblFormalization.Basic HummblFormalization.FieldCarrier HummblFormalization.CriticalLineExhibit HummblFormalization.InversionExhibit HummblFormalization.Base120 HummblFormalization.Base120.BondingRules HummblFormalization.Tenable HummblFormalization.TenableTheory
python scripts/seed_lab/admit.py
python scripts/docs-layout-check.py --check
python scripts/check_pins.py
python scripts/seed_lab/coverage_check.py
python scripts/check_license.py
```

On a fresh checkout, Lake resolves and fetches the dependencies in `lakefile.toml`.
This build skips compiling Mathlib, Physlib, and Foundation. At `d403897d`, the
commands above check 60 core statements live. The five statements in
`AshbyWissnerGross` need the full build. The 120 Base120 stubs receive textual
checks even when their `.olean` files exist. `admit.py` reports both groups
as `AXIOM SKIP` on a fresh fast build.

### Full build (includes Mathlib, Physlib, and Foundation)

```bash
lake exe cache get   # download precompiled Mathlib cache first
lake build
python scripts/seed_lab/admit.py
```

The first full build fetches external caches and can take time; reuse `.lake/` afterward.

### External kernel replay (optional)

```bash
bash scripts/seed_lab/build_lean4export.sh
python scripts/seed_lab/external_check.py
```

## Intended Uses

- Formalize HUMMBL objects with typed interfaces and machine-checked lemmas
- Keep an honest split between verified core (`admitted.json`) and open frontier (`Frontier.*`)
- Host bounded experiments (see [issue #5](https://github.com/hummbl-io/hummbl-formalization/issues/5) and [research/seed-lab/](research/seed-lab/)) without treating planned work as existing science

## Documentation & Policies

- [MISSION.md](MISSION.md) — Canonical mission and inclusion/exclusion rules
- [docs/architecture/DEV_ONBOARDING.md](docs/architecture/DEV_ONBOARDING.md) — OS setup guide, verification checklist, and common gotchas
- [docs/architecture/verification-pipeline.html](docs/architecture/verification-pipeline.html) — Self-contained interactive SVG architecture diagram
- [research/seed-lab/CONTRACT.md](research/seed-lab/CONTRACT.md) — Frozen statement identity, status dimensions, and axiom manifest contract
- [research/MATHLIB_POLICY.md](research/MATHLIB_POLICY.md) — Policy separating Init-only and Mathlib-backed checks
- [research/PINS.md](research/PINS.md) — Pin record for Lean, Mathlib, Physlib, Foundation, and `lean4export`
- [docs/protocols/BASE120_REVIEW_PROTOCOL.md](docs/protocols/BASE120_REVIEW_PROTOCOL.md) — Acceptance criteria for Base120 anchor waves
- [docs/research/2026-11-23-base120-transition-evidence-pilot.md](docs/research/2026-11-23-base120-transition-evidence-pilot.md) — Base120 transition evidence pilot

## FAQ

- **Does `lake exe hummbl_formalization` verify the proofs?** No. It only prints a banner; verification runs through `lake build`, `admit.py`, and `external_check.py`.
- **Why split Init-only targets from `lake build`?** Init-only modules compile without building Mathlib, Physlib, or Foundation `.olean`s, enabling fast CI and lightweight proof checking (note that on a fresh checkout `lake` still resolves `lakefile.toml` packages into `.lake/packages/`).
- **Why did `admit.py` fail after I edited a theorem?** Frozen statements are hashed by exact UTF-8 source bytes in `research/*/admitted.json`. Per [CONTRACT.md](research/seed-lab/CONTRACT.md), allocate a new candidate ID with `parent_ids` instead of mutating a frozen claim in place.
- **Does this repo make HUMMBL's Python/Node runtime packages formally verified?** No. Runtime packages in sibling repos do not compile against Lean; proofs here apply strictly to the typed Lean models declared in each module header.

## License

Dual-licensed under MIT OR Apache-2.0 — see [LICENSE](LICENSE), [LICENSE-MIT](LICENSE-MIT), and [LICENSE-APACHE](LICENSE-APACHE).

## Logic and linguistics pilots

`HummblFormalization.Logic` defines a small propositional proof system and
proves soundness against Boolean valuation semantics. `HummblFormalization.Linguistics`
uses indexed syntax trees and finite number/person features to prove parser
soundness for a subject--verb agreement fragment. These are typed pilots;
empirical language claims still require explicit data and evidence.
