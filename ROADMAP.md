# Roadmap

[MISSION.md](MISSION.md) says why this repository exists. [README.md](README.md)
says what is in it today. This page says what comes next, and in what order.

Each item links to the issue or pull request that holds its details. If this
page and an issue disagree about scope, the issue wins. The order is decided
here. There are no dates: work moves on when the stage before it is done.

## Now

**1. Clear the open pull requests.** Most open pull requests edit the same five
files, so every merge makes the others conflict. Clearing them comes before
starting new modules. See [Merge order](#merge-order).

- Wave 4, distributed systems and resilience:
  [#84](https://github.com/hummbl-io/hummbl-formalization/pull/84)
- Wave 5, runtime governance:
  [#128](https://github.com/hummbl-io/hummbl-formalization/issues/128)
- Cognitive ledger:
  [#129](https://github.com/hummbl-io/hummbl-formalization/issues/129)
- Hamlet commission pilot:
  [#134](https://github.com/hummbl-io/hummbl-formalization/issues/134)
- Verification upkeep:
  [#132](https://github.com/hummbl-io/hummbl-formalization/issues/132),
  [#133](https://github.com/hummbl-io/hummbl-formalization/issues/133)

**2. Finish the six Base120 pilots**
([#131](https://github.com/hummbl-io/hummbl-formalization/issues/131)). All 120
Base120 models have a stub that only proves two constructors differ. The pilots
give one model per family real content. P15 is merged; IN8, CO1, DE1, RE1 and
SY7 are in review.

## Next

**3. Connect the proofs to running code**
([#130](https://github.com/hummbl-io/hummbl-formalization/issues/130)). A proof
about a Lean model says nothing about the software it describes until the two
are compared. Extend the conformance traces to more governance modules, and
check that a runtime package actually uses them.

**4. Make verification reproducible.**

- Pin the external kernel checkers, and fail visibly when coverage drops:
  [#107](https://github.com/hummbl-io/hummbl-formalization/issues/107)
- Stop every documentation merge from breaking other pull requests:
  [#104](https://github.com/hummbl-io/hummbl-formalization/issues/104)
- Reduce cold build times without weakening trust:
  [#99](https://github.com/hummbl-io/hummbl-formalization/issues/99)

**5. Decide how to deepen the other 114 Base120 models.** Review the six pilots
together first. Did the protocol produce theorems worth having, and what did
each one cost to write and review? Then choose the next models, or stop.

## Later

- Admit the remaining Logic, Linguistics and Physics modules, which need the
  larger Mathlib, Physlib and Foundation builds. This follows
  [#132](https://github.com/hummbl-io/hummbl-formalization/issues/132).
- Compare Base120-guided discovery with generic discovery:
  [#54](https://github.com/hummbl-io/hummbl-formalization/issues/54)
- Evaluate JEPA-Anything factorization:
  [#55](https://github.com/hummbl-io/hummbl-formalization/issues/55)
- Decide whether to model the review gate, using the findings from
  [#135](https://github.com/hummbl-io/hummbl-formalization/issues/135)

## Owner decisions

- Does `semantic_review: accepted` stand in five older manifests that have no
  recorded outside review, or do they return to `pending`?
  [#105](https://github.com/hummbl-io/hummbl-formalization/issues/105)
- Are the Millennium-problem stubs rewritten here or dropped?
  [#47](https://github.com/hummbl-io/hummbl-formalization/issues/47)

## What done means

| Work | Done when |
|---|---|
| Any new module | It builds with the pinned toolchain, its statements are frozen and admitted, its header says what it is not, and someone other than the author has reviewed it |
| A deepened Base120 model | It also has a success theorem that is not a tautology, a limit or counterexample, and a witness that each main hypothesis is needed |
| A conformance bridge | Lean generates the trace, a runtime test consumes it, and CI fails when either side drifts |
| A wave | Every module in its issue is merged, or its removal is recorded in that issue |

Passing CI is not the same as being reviewed. [THREAT_MODEL.md](THREAT_MODEL.md)
explains what the checks cannot catch.

## Not planned

- Claims that HUMMBL's runtime packages are formally verified
- Claims that a Base120 model improves real decisions; that needs evidence, not
  a proof
- Papers or people as goals in themselves; they appear only as bounded modules
- A dependency on Rattle, unless a separate decision adopts it

## Wave names

Two series use the word "wave". Name the series when you cite one.

| Series | Waves |
|---|---|
| Exhibits | 1: Base120 families ([#81](https://github.com/hummbl-io/hummbl-formalization/pull/81)). 2: governance and security ([#82](https://github.com/hummbl-io/hummbl-formalization/pull/82)). 3: epistemic and audit integrity ([#83](https://github.com/hummbl-io/hummbl-formalization/pull/83)). 4: distributed systems ([#84](https://github.com/hummbl-io/hummbl-formalization/pull/84), open). 5: runtime governance ([#128](https://github.com/hummbl-io/hummbl-formalization/issues/128), open) |
| Conformance | 1: the first four trace groups. 2: [#130](https://github.com/hummbl-io/hummbl-formalization/issues/130), open |

The 120 stubs are the "breadth wave"
([#42](https://github.com/hummbl-io/hummbl-formalization/pull/42)), and the
pilots are the start of deepening. Neither belongs to a numbered series.

## Merge order

Snapshot from 2026-12-25, at `25683a4`. Delete this section once the queue is
clear.

**First, in almost any order.** These do not touch the five shared files:
[#114](https://github.com/hummbl-io/hummbl-formalization/pull/114),
[#137](https://github.com/hummbl-io/hummbl-formalization/pull/137),
[#138](https://github.com/hummbl-io/hummbl-formalization/pull/138),
[#139](https://github.com/hummbl-io/hummbl-formalization/pull/139),
[#144](https://github.com/hummbl-io/hummbl-formalization/pull/144) and
[#146](https://github.com/hummbl-io/hummbl-formalization/pull/146). #139 and
#146 both change the generated documentation index, so the second one must
regenerate it. #139 holds the rules for the pilots, so it should merge before
the remaining pilots. #138 should merge before #140 below, because both change the
statement parser and its tests.

**One at a time.** Rebase each onto main only when its turn comes:

1. [#136](https://github.com/hummbl-io/hummbl-formalization/pull/136), which
   derives one of the shared lists automatically and so removes a source of
   conflicts
2. [#140](https://github.com/hummbl-io/hummbl-formalization/pull/140),
   admission cleanup. It conflicts with #138 and must resolve that when rebased
3. [#142](https://github.com/hummbl-io/hummbl-formalization/pull/142), then
   [#143](https://github.com/hummbl-io/hummbl-formalization/pull/143), exhibit
   wave 5. #143 closes the wave's issue, so it goes second.
4. [#141](https://github.com/hummbl-io/hummbl-formalization/pull/141),
   cognitive ledger
5. [#84](https://github.com/hummbl-io/hummbl-formalization/pull/84), exhibit
   wave 4
6. [#145](https://github.com/hummbl-io/hummbl-formalization/pull/145), Hamlet
   commission pilot
7. The pilots: [#152](https://github.com/hummbl-io/hummbl-formalization/pull/152)
   (IN8), [#147](https://github.com/hummbl-io/hummbl-formalization/pull/147)
   (CO1), [#149](https://github.com/hummbl-io/hummbl-formalization/pull/149)
   (DE1), [#150](https://github.com/hummbl-io/hummbl-formalization/pull/150)
   (RE1) and [#148](https://github.com/hummbl-io/hummbl-formalization/pull/148)
   (SY7)

A pull request that is approved and conflict-free may go ahead of one that is
still waiting for changes. The order prevents repeated rebasing; it should not
leave finished work idle.
