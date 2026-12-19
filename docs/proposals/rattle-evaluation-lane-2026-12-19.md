# Proposal: Rattle / AnTT evaluation lane (read-only, no medium change)

| Field | Value |
| --- | --- |
| Status | DRAFT — proposed, not approved |
| Date | 2026-12-19 |
| Author | `pi` (session 01a28bc4, lane `ops/pi/rattle-intel`) |
| Scope | `hummbl-io/hummbl-formalization` (evaluation only) |
| Artifact state | Evaluation note at `research/rattle-anthropic/README.md` (this PR); Rattle at `github.com/anthropics/rattle` as read 2026-12-19 |
| Change authority | None implied. A proposal; the operator decides. |

## Summary

Anthropic open-sourced **Rattle** (a Rust-like, dependently-typed verified
language) on **2026-12-17**: a research preview, Apache-2.0, **"not maintained
and not accepting contributions."** It is safe to evaluate as a *reference*,
not as a dependency. **This proposal recommends a read-only evaluation lane
and explicitly rejects any change to the medium.** The mission pins Lean 4
(`MISSION.md` line 7: "Lean 4 is the medium"); a 2-day-old unmaintained preview does
not displace it.

## What is worth looking at (and what is not)

**Worth a look:**
1. `antt/` — AnTT, a Cartesian cubical type theory proof assistant that
   reports **>230,000 Mathlib theorems translated and checked**. If an AnTT
   checker consumes a `HummblFormalization` term, it is a *second, independent*
   signal in a different type theory.
2. `x86-model/` — a formal x86 + Linux process model written **in Lean** (as
   well as AnTT). Portable without adopting Rattle. It is the kernel/executable
   end of the chain our Lean work does not currently model.
3. `skills/rattle` + `skills/antt` — Agent Skills in the same frontmatter
   format as our catalog (separate catalog-admission review; not a medium
   question).

**Not worth adopting:**
- The compiler as a dependency. Research preview, unmaintained, known holes,
  unverified bootstrap.
- Any of the performance claims (verified zlib ~1.5× libdeflate; O3 backend
  "competitive with LLVM O3") as **verified** — they are Anthropic's own
  benchmarks, not independently checked.
- Any switch of medium away from Lean 4.

## Proposed scope (read-only)

A time-boxed lane that does **only** the following, recording what it finds in
`research/rattle-anthropic/`:

| Step | Question | Evidence |
| --- | --- | --- |
| E1 | Does AnTT consume a `HummblFormalization` Lean term, or only Mathlib? | one real import attempt / a read of AnTT's Lean ingestion path |
| E2 | Is `x86-model` usable standalone (Lean only), or AnTT-coupled? | a read of `x86-model/README.md` + build deps |
| E3 | Are `skills/rattle` / `skills/antt` frontmatter-compatible with our catalog? | byte diff of frontmatter keys |
| E4 | Does the threat model (`THREAT_MODEL.md`) change how we describe our own trusted base? | a claimed-vs-trusted-base comparison |

Each step is a **read or a one-off probe**, not a build dependency. No
`lakefile.toml`, no CI, no vendor tree.

## Explicit non-goals

- No switch of medium, no Rattle toolchain in CI, no new dependency.
- No re-publication of Anthropic's claims as our claims (claim-honesty
  protocol: mark as "their benchmark, unverified").
- No contribution to Rattle (repo says it is not accepting contributions).

## Proposed acceptance

The lane is "done" when the four questions in E1–E4 have either a recorded
answer or an explicit "could not determine", written into
`research/rattle-anthropic/README.md`. A "no" at any step closes that step, not
the whole note.

## Notes

- Evaluation note committed alongside (same PR) at
  `research/rattle-anthropic/README.md`.
- Intel posted to the fleet bus 2026-12-19T01:07:13Z
  (`ops/pi/rattle-intel`, request_id `4ed6c588645e4cd4bc8147d80d2884a9`).
