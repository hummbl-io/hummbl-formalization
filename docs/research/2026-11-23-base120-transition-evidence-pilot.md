---
title: "Base120 Transition Evidence Pilot"
date: 2026-11-23
owner: hummbl-dev
status: candidate
grade: C
source: "Base120 origin/main and PR75; Lewis 2017; Lewis and Wu 2022; Lu et al. 2024"
mode: persistent
---

# Base120 Transition Evidence Pilot

## Decision and scope

This pilot asks whether one typed model can represent Base120 family
transitions, navigation, and execution authority without conflating them.
It does not formalize all Base120 operators or prove runtime governance.

Canonical input: `hummbl-io/base120` (internal repo — fleet members only) `origin/main` commit
`1f87bb9a11e7765a25a207e47a3fc214f06b6e8d`. The local feature branch was
not used because it predates PR75.

## Results

| Case | Verdict | Evidence | Scope |
|---|---|---|---|
| SY has no outgoing program transition | PROVED | `langOK_SY_terminal` in `HummblFormalization.Base120.BondingRules` | Finite family relation only |
| SY -> P is navigation, not a program transition | SUPPORTED | PR75 source comment and test `test_only_co_de_go_backward_and_sy_is_terminal` | base120-lang semantics |
| `loop_minus_lang` isolates SY -> P | PROVED | Lean theorem returns exactly `[(.SY, .P)]` | Difference between loop and language relations |
| Shared operator/authority semantics | UNRESOLVED | No common model reviewed | Requires a separate typed experiment |

`PROVED` means Lean accepted the named finite statement under the repository
pin. `SUPPORTED` means primary implementation evidence supports the scoped
claim; it is not a new Lean theorem in this research worktree.

## Primary-source findings

1. **Program admissibility and navigation are different relations.** PR75
   states that SY is terminal and that the Hexad's closing SY -> P edge is
   navigation, not a program transition. The existing Lean theorem
   `loop_minus_lang` independently computes that exact difference.
   Confidence: 0.98 for the scoped implementation claim [PRIM, 2026-11-23].

2. **A symbolic bridge must separate communication, semantic interpretation,
   and verification.** Lewis (2017) and Lewis and Wu (2022) describe
   translating expressions, reinterpreting results, and then verifying selected
   properties with Lean metaprogramming. Mathematica may be informative,
   trusted as an oracle, or checked case by case. Confidence: 0.95 [PRIM, 2026-11-23].

3. **Compiler acceptance does not establish semantic fidelity.** Lu et al.
   (2024) use Lean compiler feedback and human evaluation as distinct
   evaluation surfaces for autoformalization. This supports keeping formal
   elaboration and informal-claim review separate. Confidence: 0.90 [PRIM, 2026-11-23].

## Evidence contract

Every future result should bind a canonical HUMMBL object to an immutable
commit and content hash, then record its informal claim, formal statement,
assumptions, verdict, exact evidence, falsification condition, semantic review,
and reproduction status. `EXECUTION_ERROR`, `TIMEOUT`, `UNRESOLVED`, and
`REFUTED` are different outcomes.

`hummbl-tuples` already distinguishes source-grounding `EVIDENCE`, scoped
verifier `ATTEST`, and later `PROMOTION_RECEIPT`; this pilot reuses that
boundary rather than inventing a parallel evidence model.

## Wolfram boundary

The finite Base120 transition pilot needs only enumeration and Lean checking.
Wolfram or SymPy belongs in a later symbolic track where simplification,
constraint solving, or counterexample candidates exceed stdlib enumeration.
Generated expressions remain untrusted until independently checked.

## Limitations and falsification conditions

- The Lean results concern finite relations, not the meaning of named mental
  models or the authority to execute an action.
- PR75 is implementation evidence, not independent mathematical proof.
- The papers guide architecture; they do not validate this repository's
  translation or oracle implementation.
- A valid counterexample would be a canonical source showing SY -> P is a
  program transition, or a typed model in which navigation and execution
  authority are silently identified.
- Fresh Lean elaboration in the isolated worktree was `EXECUTION_ERROR`:
  dependency resolution failed while fetching the pinned `Forgive` revision.
  This is not a source refutation or a fresh proof receipt. The `PROVED` rows
  cite existing kernel-checked declarations reviewed in the original checkout.
- Independent clean-room reproduction was not completed.

## Sources

- Base120 PR75: https://github.com/hummbl-io/base120/pull/75 (internal repo — fleet members only)
- Canonical AST: https://github.com/hummbl-io/base120/blob/main/base120lang/ast_nodes.py (internal repo — fleet members only)
- Lewis (2017): https://arxiv.org/abs/1712.09288 and https://doi.org/10.4204/EPTCS.262.4
- Lewis and Wu (2022): https://arxiv.org/abs/2101.07758 and https://doi.org/10.1007/s10817-021-09611-1
- Lu et al. (2024): https://arxiv.org/abs/2406.01940
- Tuple boundary: `hummbl-tuples/docs/research/SCIENTIFIC_GROUNDING.md`

## Open questions

- Which Lean type should distinguish program transition, navigation, advisory
  stop, and operator-authorized execution?
- Should the pilot's existing theorems receive a shared claim/evidence schema
  before adding new declarations?
- Which independent reviewer should perform semantic review?
