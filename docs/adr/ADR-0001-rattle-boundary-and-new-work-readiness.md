---
version: 0.1.0
---

# ADR-0001 — Rattle/AnTT evaluation boundary and readiness for new work

| Field | Value |
| --- | --- |
| Status | **proposed** — operator decision required; nothing here authorizes work |
| Owner | Reuben Bowlby |
| Decision owner | Reuben Bowlby (OWNER) |
| Prepared by | `pi` (session 01a28abd, lane `ops/pi/rattle-intel`) |
| Date | 2026-12-19 |
| Related | `docs/proposals/rattle-evaluation-lane-2026-12-19.md` (merged in #96), `docs/proposals/rattle-usecase-catalogue-2026-12-19.md` (#97), pairing section (#98), `hummbl-io/agents#227` (Anvil disk survey) |
| Supersedes | none |
| Superseded by | none |

---

## Context

Anthropic open-sourced **Rattle** on 2026-12-17: a Rust-like, dependently-typed
language whose contracts and proofs are written in **AnTT** (a Cartesian cubical
type theory), with a formal **x86 + Linux process model** written in Lean *and*
AnTT. The repo states it is a **research preview — not maintained, not accepting
contributions, not security audited**; its trusted base includes an unverified
AnTT/Rust bootstrap, and its x86/Linux model's match with reality is *tested,
not proved*. Every performance and verification claim is Anthropic's own and is
**unverified here**.

`MISSION.md` pins the medium: **"Make HUMMBL checkable in Lean 4 … Lean 4 is the
medium."** So the decision is not whether to switch languages; it is which
Rattle-adjacent work is in bounds, and what HUMMBL would need in place before
starting work that leaves the current medium.

## Decision drivers

1. **Claim honesty** — no Rattle claim may be republished as ours; its own caveats travel with any use.
2. **Medium stability** — `MISSION.md` fixes Lean 4; changing it is an operator decision.
3. **Cost of ownership** — upstream is unmaintained and accepting no contributions; anything adopted is effectively forked and owned by us.
4. **Capacity** — this repo builds through a single self-hosted full-build lane; Anvil runs near disk/commit ceilings.
5. **Checkability** — any new surface must be admittable by the existing Seed Lab gates, not bolted on.

## Options considered

| Option | Summary | Medium change | Upstream dependency |
| --- | --- | --- | --- |
| **A. Reference-only (status quo + probes)** | Keep Rattle as a read-only reference; finish probes 16–18; record findings. | No | No |
| **B. Scoped C-ABI reference prototype** | Pinned, read-only upstream checkout; a single `extern "C"` kernel prototype outside CI, to measure the FFI proof boundary and cost. | No | No CI dependency; not vendored |
| **C. Adopt Rattle/AnTT as infrastructure, or add a backend (e.g. WASM)** | Treat Rattle as a build dependency, or extend it to a new target. | Yes (toolchain) | Yes — maintained fork required |

## Decision

**TBD — to be recorded by the decision owner.** Until a decision is recorded
here, this ADR authorizes nothing: no dependency, no toolchain change, no
backend work, no contribution to upstream.

## Consequences

- **If A:** zero ownership cost; probes may still close the question. Knowledge stays in `research/`.
- **If B:** bounded prototype cost; produces evidence on the FFI boundary ("contracts are axioms; no theorem covers the executable") without touching the medium or CI.
- **If C:** we take on maintenance of an unmaintained preview, a second toolchain in CI, and a new claim surface — with a single build lane and current disk headroom as constraints.

## Readiness note

Assessed 2026-12-19 from the repo state, CI configuration and live fleet telemetry.

| Class of new work | Readiness | Basis |
| --- | --- | --- |
| **Lean exhibits/proofs inside the medium** | **Prepared** | Toolchain pinned `leanprover/lean4:v4.34.1` (`lean-toolchain`); `scripts/seed_lab/` provides `admit.py`, `coverage_check.py`, `external_check.py`, `statement_identity.py`; CI runs Seed Lab (Init-only), build, External kernel check (leanchecker); waves #79–#85 demonstrate the shape |
| **Adapters/seams (C ABI, FFI, porting a checker)** | **Partly** | Rattle documents `extern "C"` imports, `extern "C" fn` exports, callbacks and `#[repr(C)]` structs, but an import's contract is an axiom and "no theorem covers the resulting executable". No C/musl lane, no pinned upstream checkout, no adapter test harness here |
| **New language/backend (WASM; adopting AnTT/Rattle as infrastructure)** | **Not prepared, not authorized** | Upstream is unmaintained and not accepting contributions; WASM is not a stated Rattle target; the medium is fixed by `MISSION.md` and changes only by operator decision |
| **Fleet tooling around any of it** | **Mechanically prepared, throughput-limited** | Signed review/gate/commit paths exist; limits below |

**Constraints with receipts (2026-12-19):**

- **One full-build lane.** PR #97's `build` job `155756454305` was `in_progress` from 10:57:04Z past 12:12Z, with eight repaired branches queued behind it.
- **Disk and pressure.** `DISK_HEALTH` (10:38:17Z): free `C:` **3.2% (32G/999G)**, `worktrees=369`. `ANVIL_PRESSURE_ALERT` (12:07:10Z): commit **85.3%**, 9 agent sessions.
- **Review capacity.** `lineage=enforce` means a same-lineage accept does not count on governance surfaces; wave PRs #79–#84 were each at **1 accept** and `#90` had no `AUTHOR_MODEL` row.
- **Governance limits.** Fleet scripts are stdlib-only; Lean dependencies are pinned via `lake-manifest.json`; the medium is mission-fixed.

**What would raise readiness (checklist, none of it started):**

1. A recorded decision in this ADR (option A, B or C) with its claim boundary.
2. For B or C: a pinned upstream commit and a read-only checkout policy (no vendoring into CI).
3. A C/musl toolchain lane plus adapter tests, so the FFI axiom boundary is visible rather than assumed.
4. A docs-only fast path or second build lane, so documentation changes cannot hold the full builder for over an hour.
5. Disk headroom from the `hummbl-io/agents#227` reclaim candidates (no deletion performed by this ADR).
6. `AUTHOR_MODEL` declared for every PR and a second distinct-lineage seat routed in the same turn as the first accept.

## Evidence

- `MISSION.md` ("Lean 4 is the medium"), `lean-toolchain` (`leanprover/lean4:v4.34.1`).
- `scripts/seed_lab/{admit,coverage_check,external_check,statement_identity}.py`; `.github/workflows/lean_action_ci.yml` jobs: Seed Lab (Init-only), build, External kernel check (leanchecker).
- `github.com/anthropics/rattle` — `README.md` (research preview, not maintained, trusted base, open question "Proving FFI"), `rattle/compiler/backend/abi/ffi/README.md` ("Calling C and Rust"), `rattle/docs/GUIDE.md` ("Verified FFI"), `x86-model/README.md` and `x86-model/x86/docs/CLAIM.md` — read 2026-12-19.
- Fleet telemetry rows: `DISK_HEALTH` 2026-12-19T10:38:17Z; `ANVIL_PRESSURE_ALERT` 2026-12-19T12:07:10Z; Build job `155756454305` started 2026-12-19T10:57:04Z.
- Review-gate observations: wave PRs #79–#84 at 1 accept; `#90` without `AUTHOR_MODEL`.

## Open questions

1. Does AnTT accept a `HummblFormalization` term, or only Mathlib-shaped input? (probe 16)
2. Is a C-ABI prototype materially better evidence than Rust + an SMT-backed verifier (e.g. Verus) for the same risk? (probe 18)
3. Which build-lane shape (docs fast path, second lane, or queue time-boxing) is acceptable to the operator?
4. Does any Rattle-derived surface belong in the public `oss` tree, or evidence-only in this private/dev repo?

## Decision record

| Date | Decision | By | Evidence |
| --- | --- | --- | --- |
| — | *(not yet recorded)* | — | — |
