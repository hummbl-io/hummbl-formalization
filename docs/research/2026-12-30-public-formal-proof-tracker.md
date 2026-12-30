# Public Formal Proof Candidates — Companion Reproduction Tracker

Date: 2026-12-30
Status: research note and active reproduction tracker (not admitted; nothing here changes Lean proofs or claims).
Canonical catalog: `hummbl-io/agents` `docs/research/2026-12-30_public-formal-proof-candidates.md` (PR `#3206`, entries `PF-01`–`PF-35`).

## Why this companion tracker exists

`hummbl-io/agents` holds the cross-ecosystem catalog of 35 mathematicians and research groups publicly sharing machine-checked proofs across Lean 4, Isabelle/HOL (AFP), Rocq (formerly Coq), Agda/HoTT, HOL Light, Metamath, and SAT-verified combinatorics.

This companion tracker in `hummbl-formalization` focuses strictly on **reproduction execution and transferable Lean 4 engineering patterns** for this repository:

- What we clone, build, and independently re-prove in Lean 4 (and selected cross-prover comparisons).
- Which concrete mechanisms (problem/solution extraction, linter configs, `leanblueprint` dependency graphs, axiom checks) are worth adapting here.
- Exact host, commit SHA, toolchain, and resource constraints (Anvil and Delta are both currently resource-constrained, so heavy Mathlib clones must be staged one at a time and cleaned up or offloaded as needed).

See also [the similar-repositories note](2026-12-25-similar-public-repositories.md) for projects closest in subject matter to Base120.

---

## Wave 1–3 Reproduction Queue

Status vocabulary matches the canonical catalog: `candidate` → `cloned` → `built` → `reproduced` → `studied` / `deferred`.

| ID | Mathematician(s) | Upstream Repo / Hub | Prover | Tier | Status | Notes / Pinned SHA |
|---|---|---|---|---|---|---|
| `PF-01` | David Renshaw | `github.com/dwrensha/compfiles` | Lean 4 (`v4.37.1`) | `S` | `cloned` | Pinned `4c1009c1d328939f3bb9923ffb62a796356d31da` on Anvil; Wave 1 build & independent re-proof in progress |
| `PF-02` | Boris Alexeev | `github.com/plby/lean-proofs` | Lean 4 | `S` | `candidate` | Next Wave 1 drill after `PF-01` (stage after reclaiming Mathlib cache disk space) |
| `PF-03` | Thomas Bloom + Google DeepMind | `erdosproblems.com` / `github.com/google-deepmind/formal-conjectures` | Lean 4 | `S` | `candidate` | Open conjecture statements; reference for recording open Base120 questions |
| `PF-04` | Terence Tao et al. | `github.com/teorth/pfr` | Lean 4 | `M` | `candidate` | Wave 2 blueprint study (`leanblueprint` decomposition & Mathlib upstreaming) |
| `PF-06` | Rémy Degenne et al. | `github.com/remydegenne/brownian-motion` | Lean 4 | `M` | `candidate` | Wave 2 blueprint study (staged Mathlib-atop-Mathlib formalization) |
| `PF-07` | Patrick Massot et al. | `github.com/leanprover-community/sphere-eversion` | Lean 4 | `M` | `candidate` | Origin of `leanblueprint`; informal-to-formal dependency graph patterns |
| `PF-15` | Joseph Tooby-Smith et al. | `PhysLean` / `HepLean` | Lean 4 | `M` | `candidate` | Dual-tier curation (`Physlib` vs `PhyslibAlpha`) and domain notation |
| `PF-17` | FormalizedFormalLogic | `github.com/FormalizedFormalLogic` | Lean 4 | `M` | `candidate` | Modular metamathematics & logic libraries |
| `PF-35` | Freek Wiedijk / Marijn Heule / Timothy Gowers | `cs.ru.nl/~freek/100/` / DRAT / Polymath | Multi | `S`–`L` | `candidate` | Wave 3 cross-prover comparison (Lean 4 vs Isabelle AFP vs Rocq MathComp) |

Full 35-entry catalog (`PF-01`–`PF-35`, including Isabelle/HOL AFP `PF-18`–`PF-23`, Rocq/MathComp & `Coq-BB5` `PF-24`–`PF-28`, Agda/HoTT `PF-29`–`PF-32`, and HOL Light / Metamath `PF-33`–`PF-34`) is maintained in `hummbl-io/agents/docs/research/2026-12-30_public-formal-proof-candidates.md`.

---

## Early Patterns Observed (`PF-01` Static Inspection @ `4c1009c1`)

Even before completing the first build, inspecting `dwrensha/compfiles` (`4c1009c1d328939f3bb9923ffb62a796356d31da`) surfaced three concrete patterns relevant to `hummbl-formalization`:

1. **Inline problem/solution separation (`ProblemExtraction`):** `problem_file`, `problem`, `determine`, and `snip begin`/`snip end` keep statements and proofs in one file while mechanically extracting spoiler-free problem statements (`lake exe extractProblems`) and checking independent solution files (`checkSolution`).
2. **Import-leakage discipline:** Extracted problem statements use `public import Mathlib` so narrow imports do not leak proof hints, while solution files keep minimal imports.
3. **Strict Lean 4 linter defaults in `lakefile.toml`:** `autoImplicit = false`, `relaxedAutoImplicit = false`, `weak.linter.style.multiGoal = true`, and `weak.linter.style.cdot = true`.

---

## Reproduction Receipts

*(Append verified build + independent re-proof receipts here as each Wave item completes.)*
