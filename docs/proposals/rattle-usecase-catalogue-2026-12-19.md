# Proposal: Rattle / AnTT use-case catalogue for HUMMBL

| Field | Value |
| --- | --- |
| Status | DRAFT — evaluation stimulus, not approved |
| Date | 2026-12-19 |
| Author | `pi` (session 01a28abd, lane `ops/pi/rattle-intel`) |
| Scope | `hummbl-io/hummbl-formalization` (evaluation only; no dependency or medium change) |
| Artifact state | `github.com/anthropics/rattle` as read 2026-12-19; companion eval note at `research/rattle-anthropic/README.md` and eval-lane proposal at `docs/proposals/rattle-evaluation-lane-2026-12-19.md` on `hummbl-io/hummbl-formalization#96` (head `6ee71cf`) |
| Change authority | None implied. This document proposes candidates; the operator decides. |

## Summary

This catalogue lists **18 candidate use cases** for Rattle / AnTT that HUMMBL
could evaluate. It follows the 2026-12-19 intel signal (bus 01:07:13Z) and the
signed brainstorm (bus 01:35:35Z, `signer_key_id=pi:e893813d00fd7ea2`).

Nothing here is an adoption proposal. Rattle is a **research preview**
("not maintained and not accepting contributions"), **not security audited**,
with known holes and a trusted base that includes an unverified bootstrap and
an x86/Linux model whose match with reality is **tested, not proved**. Every
Rattle claim below is Anthropic's, as the repo states it, and is **not
independently verified here**.

## Claim boundary

Repeated from `research/rattle-anthropic/README.md` so this catalogue cannot be
read without it:

- **Not security audited**; the README says not to use it for deployment or for
  verifying untrusted code.
- Known holes exist in both AnTT and Rattle; more may exist.
- The trusted base includes the Rattle→MIR frontend, the unverified AnTT + Rust
  bootstrap, and the x86/Linux model (assumptions tested, not proved).
- Rattle gives no guarantees for a program built without proofs.
- The performance and verification demos (verified zlib ~1.5× libdeflate, O3
  backend "competitive with LLVM O3", >230,000 Mathlib theorems translated and
  checked) are **Anthropic's own benchmarks**, not reproduced here.

## How to read a candidate

Each candidate names a group, why HUMMBL might care, a **read-only first step**
(no build, no dependency), and a rough size band: **S** ≤ one afternoon,
**M** days, **L** weeks or more.

Paths in a candidate are relative to the **Rattle repository**
(`github.com/anthropics/rattle`) unless they carry a `owner/repo:` prefix.
Candidates 4, 6, 7, 8 and 18 read code that lives outside this repository —
in `hummbl-io/agents` (review gate, rules, runner autoscaler, bus preflight,
standing-facts validator) and `hummbl-io/anvil-bin` (`bus-global.py`) — and
those prefixes are stated in the table below.

## The catalogue

| ID | Group | Candidate | Size | First read-only step |
| --- | --- | --- | --- | --- |
| 1 | A formalization | AnTT as an independent second checker | M | read `antt/README.md` + test whether one `HummblFormalization` term is expressible |
| 2 | A formalization | Lean x86+Linux process model as reference semantics | M | read `x86-model/README.md` + `x86-model/x86/docs/CLAIM.md` |
| 3 | A formalization | Proof-carrying receipts for KRINEIA | L | read `rattle/docs/THREAT_MODEL.md` + the `requires`/`ensures` contract model |
| 4 | A formalization | Mechanize the review-gate state machine | M | write a state list from `hummbl-io/agents:scripts/check_bus_review_gate.py` |
| 5 | A formalization | Prove KRINEIA hash-chain append-only/tamper-evidence properties | M | extract the exact algorithm from the chain code |
| 6 | A formalization | Prove authority/lane-order lattice no-escalation invariants | L | enumerate authority rules from `hummbl-io/agents:rules/` |
| 7 | B infra | Prove runner-autoscaler admission never exceeds mem/disk floors | S | read the `hummbl-io/agents:infra/runners/runner_autoscaler.py` admission predicate |
| 8 | B infra | Prove bus message preflight/parser fail-closed | S | enumerate grammar from `hummbl-io/agents:scripts/bus_message_preflight.py` + `hummbl-io/anvil-bin:bus-global.py` |
| 9 | B infra | Verified secret/redaction pattern scanner | L | scope the pattern set from existing scanners |
| 10 | B infra | Proof-bearing firmware for edge nodes | XL | far horizon; no first step now |
| 11 | C agent/product | LLM-writes-code proof-check loop as an acceptance gate | M | read `rattle/docs/GUIDE.md` + the two shipped skills |
| 12 | C agent/product | Verified-skill catalog tier with formal contracts | S | frontmatter diff already measured (0/2 pass `fleet-skill-smoke`) |
| 13 | C agent/product | Use Anthropic's shipped skills as reference + proof-authoring evals | S | read `skills/rattle`, `skills/antt`; run a small eval |
| 14 | C agent/product | "Checked by proof, not only by tests" as a claim-honesty boundary | S | draft the boundary statement for our evidence tiers |
| 15 | C agent/product | THREAT_MODEL trusted-base field as template for our evidence tiers | S | map the field list to our evidence grades |
| 16 | D probe | Spot-check the 230k Mathlib translation on one `HummblFormalization` term | S | one term, one translation attempt |
| 17 | D probe | Check whether `x86-model` Lean files build standalone | S | read its build instructions and deps |
| 18 | D probe | Port one small validator (standing_facts or review gate) to size the proof burden | M | pick `hummbl-io/agents:scripts/standing_facts.py` or `hummbl-io/agents:scripts/check_bus_review_gate.py`, count states/rules |

### Group A — Formalization (1–6)

- **1 — AnTT as an independent second checker.** AnTT is a Cartesian cubical
  type theory checker and reports >230,000 Mathlib theorems translated and
  checked. A second checker in a different type theory is a *differential*
  signal, not a replacement for Lean 4. First step: whether AnTT can consume one
  `HummblFormalization` term at all.
- **2 — Lean x86+Linux process model as reference semantics.** `x86-model/` is
  written in Lean as well as AnTT, and boots Linux. Portable without adopting
  Rattle; it is the executable end of the chain our Lean work does not model.
- **3 — Proof-carrying receipts for KRINEIA.** Rattle's thesis is a contract
  proved down to the executable's bytes; the strongest form of receipt is a
  proof obligation, not only a signature + hash chain. The caveats (trusted
  base, model-vs-reality) are exactly a claim-honesty boundary.
- **4 — Review-gate state machine mechanized.** Encode the merge-gate transitions
  (two independent accepts, lineage separation, no same-lineage count on
  governance surfaces) and prove no path reaches "merged" without them.
- **5 — KRINEIA hash chain.** Prove the append-only / tamper-evidence
  properties of the chain's byte-level algorithm (injective verification, no
  undetected insertion/deletion).
- **6 — Authority / lane lattice.** Model tiers, operator override and lane
  ownership as a finite lattice; prove no escalation without a grant.

### Group B — Infrastructure (7–10)

- **7 — Runner autoscaler admission.** Model the admission predicate (`mem_available`,
  disk floor, active JIT, busy workers) and prove an admitted job never exceeds
  the floor; starvation under fairness assumptions is a second, separate claim.
- **8 — Bus message preflight/parser.** Prove the preflight/parser is total and
  fails closed on malformed rows, and never turns a bad message into a recorded
  one.
- **9 — Verified redaction/secret-pattern scanner.** A scanner proved never to
  return "clean" on the class it claims to cover. Research-grade scope; listed
  for completeness.
- **10 — Proof-bearing firmware for edge nodes.** Far horizon; no first step.

### Group C — Agent and product (11–15)

- **11 — LLM-writes-code proof-check loop.** Rattle's stated thesis — formal
  verification matters when LLMs write most of the code. Candidate acceptance
  gate: no proof, no merge.
- **12 — Verified-skill catalog tier.** A catalog tier for skills that carry
  formal contracts; admission would require augmented frontmatter (the shipped
  skills already fail `fleet-skill-smoke` 0/2 on `version` and `execution-mode`).
- **13 — Anthropic's skills as reference + proof-authoring evals.** They use the
  Agent Skills format (name/description/license). Reference, not admission; a
  live example of Anthropic using the format outside Claude Code.
- **14 — "Checked by proof, not only by tests".** A customer-facing
  claim-honesty boundary distinguishing proof from test evidence.
- **15 — THREAT_MODEL as evidence-tier template.** Use the repo's trusted-base
  field list as a template for our own evidence tiers.

### Group D — Cheap read-only probes (16–18)

- **16 — Spot-check the Mathlib translation** on one `HummblFormalization` term.
- **17 — Does `x86-model` build standalone in Lean**, or is it AnTT-coupled?
- **18 — Port one small existing validator** (standing_facts or the review gate)
  to estimate the proof burden.

## Suggested first three

Do the **D probes first** (16, 17, 18). They are read-only, cheap, and answer
whether any of the larger items (1–6) is real before anyone spends a week on it.
If all three come back negative, the catalogue is closed as a reference only.

## Pairing with other languages

Rattle is an executable/refinement arm, not a replacement for the medium and not
a library ecosystem. Pair it only where the seam is stated in the repo, and name
the unproved boundary every time.

| Pair | Seam | Status in the repo | Use |
| --- | --- | --- | --- |
| **C** | `unsafe extern "C"` imports, `extern "C" fn` exports with `#[unsafe(no_mangle)]`, callbacks, `#[repr(C)]` structs | Documented in `rattle/compiler/backend/abi/ffi/README.md`; an import's contract is an axiom and "no theorem covers the resulting executable" (README open question) | Verified kernels called from unverified code |
| **Rust** | The FFI README covers "Calling C and Rust"; the bootstrap runs through the Rust toolchain | Documented as an FFI target; the Rust toolchain is part of the trusted base | Unverified prototype in Rust, verified core in Rattle |
| **Lean 4** | Shared model: `x86-model/` is written in Lean as well as AnTT; AnTT ingests Mathlib | Documented | Model-level proofs and specs in Lean, executable refinements in Rattle — matches `MISSION.md` (Lean 4 is the medium) |
| **AnTT** | Contracts and proofs are written in AnTT (Cartesian cubical type theory) | Native | Second, independent checker in a different type theory |
| **Bazel / Starlark** | Build workspace; the compiler links AnTT libraries | `bazel/` rules present | Building a Rattle lane inside an existing Bazel workspace |
| **LLVM** | None — comparison only | README claims an O3 backend "competitive with LLVM O3" (Anthropic's benchmark, unverified here) | Performance baseline, not an interface |

**Consumers with a C ABI** — Python (`ctypes`/`cffi`), Node (N-API), Go (`cgo`),
OCaml or Haskell FFI — can call verified code, but they are orchestration, not
verified surface.

**Not stated pairings.** WebAssembly is not a Rattle target in the repo; a WASM
backend would be new work. Swift, Zig and LLVM appear as design influences in
the README (generics, compiler design, optimizations), not as interop paths.

**Recommended shape for HUMMBL.** Keep Lean 4 as the medium. Use the C ABI as
the practical seam between verified kernels and the Python/TypeScript fleet
tooling, and treat every FFI contract as an axiom: state that the executable is
not covered by a theorem. For Rust-shaped code the lower-risk near-term pair is
Rust with an SMT-backed verifier (e.g. Verus); Rattle is the research bet for
"proofs down to bytes".

## Explicit non-goals

- No switch of medium (Lean 4 remains the medium, per `MISSION.md`).
- No Rattle toolchain in CI; no new dependency; no vendor tree.
- No contribution to Rattle (the repo says it is not accepting contributions).
- No re-publication of Anthropic's claims as ours (they stay marked unverified).

## Relation to other documents

- `docs/proposals/rattle-evaluation-lane-2026-12-19.md` (same PR #96) — the
  narrow E1–E4 evaluation lane; this catalogue is the wider candidate space.
- `review-packets/2026-12-19-rattle-antt-skills-admission.md` (hummbl-io/agents)
  — catalog-admission review of the two shipped skills (recommend: not admitted).
- `research/rattle-anthropic/README.md` (same PR #96) — the primary-source note.
- Bus: intel 2026-12-19T01:07:13Z; recs executed 01:11:48Z; signed brainstorm
  01:35:35Z (`signer_key_id=pi:e893813d00fd7ea2`).

## Acceptance and recheck

This catalogue is done when each candidate has a recorded yes/no/"could not
determine" from a read-only probe, or is parked with a reason. Recheck when a
Rattle release (unlikely: not maintained) or a newer AnTT/Mathlib translation
changes the premise, or when the D probes return.

## Evidence

- `github.com/anthropics/rattle` → `README.md`, `rattle/docs/THREAT_MODEL.md`,
  `rattle/docs/GUIDE.md`, `antt/README.md`, `x86-model/README.md`,
  `x86-model/x86/docs/CLAIM.md`, `skills/rattle/SKILL.md`, `skills/antt/SKILL.md`
  (read 2026-12-19).
- `rattle/compiler/backend/abi/ffi/README.md` (extern "C" imports/exports, callbacks,
  unproved contracts), `rattle/docs/GUIDE.md` "Verified FFI", and the README open
  question "Proving FFI" — read 2026-12-19.
- `research/rattle-anthropic/README.md` and the eval-lane proposal (PR #96).
- `review-packets/2026-12-19-rattle-antt-skills-admission.md` (hummbl-io/agents).
- Signed bus brainstorm, 2026-12-19T01:35:35Z.
