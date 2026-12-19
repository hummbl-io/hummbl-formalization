# Rattle / AnTT (Anthropic) — evaluation note

| Field | Value |
| --- | --- |
| Status | DRAFT — evaluation note, not a proposal to adopt |
| Date | 2026-12-19 |
| Author | `pi` (session 01a28bc4, lane `ops/pi/rattle-intel`) |
| Scope | `hummbl-io/hummbl-formalization` (evaluation only; no code change proposed) |
| Change authority | None implied. This note records an intel signal and a reading; it does not propose changing the medium. |
| Claim boundary | Everything below about Rattle is **as the repo states it**, read from primary sources on 2026-12-19. The performance and verification claims are Anthropic's own and are **not independently verified by this note**. |

## Why this note exists

Anthropic open-sourced **github.com/anthropics/rattle** on **2026-12-17**
(research preview, Apache-2.0). It is directly adjacent to the mission
(`Make HUMMBL checkable in Lean 4`) — but **not a replacement for Lean 4**.
The mission pins the medium (`MISSION.md` line 7: "Lean 4 is the medium"), and this note
preserves that: the only question here is *what, if anything, is worth
reading or borrowing*, not whether to change language.

## What Rattle claims to be

A Rust-like, dependently-typed language whose thesis is that **formal
verification is critical when LLMs write most code**. Three artifacts:

| Folder | Contents |
| --- | --- |
| `rattle/` | the language: compiler, program logic, stdlib, examples |
| `antt/` | **AnTT** — a Cartesian cubical type theory proof assistant; contracts + proofs are written in it |
| `x86-model/` | a formal x86 + Linux process model, in Lean **and** AnTT |

Stated goals: end-to-end verification "down to the executable's bytes";
memory safety by default; target 10× faster debug builds than Rust and
<100 ms incremental; a self-hosted O3 backend "competitive with LLVM O3".

Demos they claim (their benchmarks, unverified here): a verified zlib ~1.5×
faster than libdeflate (inline AVX-512 proved); a verified ray tracer proved
from the rendering equation; >230,000 Mathlib theorems translated and checked
in AnTT.

## The claim boundary — their own caveats (README)

- **Not security audited**; "should not be used for deployment or verification
  of untrusted or malicious code."
- Known holes in both AnTT and Rattle; more may exist.
- Trusted base includes the Rattle→MIR frontend (no defined surface semantics
  yet), the **unverified AnTT + Rust toolchain** that bootstraps it, and the
  x86/Linux model whose match to reality is **tested, not proved**.
- "Rattle makes no guarantees for a program that's built without proofs."
- Repo header: **"Research preview. Not maintained and not accepting contributions."**

## Relevance to this repo (honest, bounded)

1. **AnTT ingests Lean/Mathlib.** It reportedly checks >230,000 Mathlib
   theorems. If true, AnTT is a second checker in a different type theory.
   *What to check:* does AnTT actually consume our Lean terms, or only
   Mathlib-shaped ones? Does it give an independent signal or just a
   re-check?
2. **`x86-model/` is written in Lean** (as well as AnTT). A Lean model of x86
   + Linux with a real kernel booting on it is portable *without* adopting
   Rattle — a reference for the kernel/executable end of the chain, which
   our Lean work does not currently model.
3. **It ships Agent Skills** (`skills/rattle`, `skills/antt`) in the same
   frontmatter format our catalog uses — a live example of Anthropic using
   the skill format outside Claude Code. Relevant to the *catalog* question,
   not the *medium* question (see the sibling catalog-admission review).
4. **Proof-carrying code as receipt.** A contract that travels to the
   executable's bytes is the strongest possible form of receipt; the caveats
   (trusted base, model-vs-reality) are exactly a claim-honesty boundary
   HUMMBL cares about.

## What this note does NOT recommend

- **Not** switching the medium to Rattle or AnTT. The mission pins Lean 4;
  a research preview that is "not maintained and not accepting contributions"
  does not displace it.
- **Not** adding Rattle as a dependency. No production use; no build change.
- **Not** treating the performance/verification claims as verified.

## Reading list (primary sources only)

- `github.com/anthropics/rattle` → `README.md`
- `rattle/docs/GUIDE.md` (the language guide; "read once, 5,000 tokens")
- `rattle/docs/THREAT_MODEL.md` (trusted base — read before trusting any claim)
- `antt/README.md` → "trusted base"
- `antt/docs/primer.md` (AnTT intro)
- `x86-model/x86-user/docs/CLAIM.md`, `x86-model/x86/docs/CLAIM.md` (assumptions)

## Open questions (parked, not blocking)

- Does AnTT's Lean ingestion actually cover a `HummblFormalization` term, or
  is the Mathlib path a one-way translation?
- Is the Lean `x86-model` usable standalone as a reference model, or is it
  coupled to AnTT?
- Is the `skills/rattle` + `skills/antt` skill format byte-identical to ours
  (frontmatter keys), enough to diff for catalog-admission?
