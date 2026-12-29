# Four claims to review in 2027

**Working notes for a non-author reviewer.** These statements were pending
at [the source revision](https://github.com/hummbl-io/hummbl-formalization/tree/d4d14defa35ace6a132995043dd0bd45db9e760a).
The examples below distinguish each claim from a stronger reading. They
leave the [formal and semantic decisions](seed-lab/CONTRACT.md) separate.

Each quotation comes from the [claims index](claims-index.json). The digest
identifies the corresponding frozen statement under `statement-identity.v0.2`.
The [tests](../tests/test_semantic_pilot.py) check that both complete manifests
still match the four quotations and digests. A mismatch calls for rereading
the changed claim, its definitions and the downstream explanation. A passing
test cannot decide whether an interpretation is faithful.

## How many responses are necessary?

Read the [finite regulator source](../HummblFormalization/AshbyFiniteVariety.lean)
alongside its [two admissions](ashby-finite-variety/admitted.json). The broad
title can suggest that every regulator must distinguish every disturbance.
The bound concerns a response assignment with an explicit injectivity premise.

### ashby-finite.fin-pigeonhole

> For natural numbers k < d, every map from Fin d to Fin k sends two distinct inputs to the same output.

Signature SHA-256 `e420c760dec6a8b6ba9cfb41158ca7987a5afada83183e9d4f4edc3b5fc79210`

**What fails if the inequality changes?** At two inputs and two outputs the
identity has no collision. At two inputs and zero outputs there is no map at
all. A statement about every such map holds vacuously there. An empty
domain and codomain, by contrast, have one map, the empty injection.

Across all input and output sizes from zero through three there are 60
maps. Of these, 24 are injective. All 10 maps with fewer outputs than
inputs have a collision. These counts are finite checks of the examples.
Lean proves the result for all natural sizes.

### ashby-finite.requisite-variety-lower-bound

> For natural numbers d and k, an injective assignment of d disturbances to k responses requires d ≤ k.

Signature SHA-256 `dccdd0c1d81dd48e6d4f0b3a1b15f63e7bd0379d91fd0b90ef03c9ddfa862956`

**Can the same action work twice?** Two disturbances and one action suffice
to test the inference. If the action always succeeds, one response handles
both disturbances. If it always fails, no action succeeds for two different
disturbances, yet the controller fails. Neither premise by itself gives the
bound. If the controller succeeds for every disturbance and each action
succeeds for at most one, two disturbances assigned the same action must
be identical. That is the injectivity this theorem needs.

The [fixed-target definition](../HummblFormalization/AshbyWissnerGross.lean)
permits a constant regulator. [SystemsExhibit](../HummblFormalization/SystemsExhibit.lean)
uses a stronger condition that separates outcomes even away from the target.
With three disturbances and three actions, an action that succeeds only on
its matching disturbance may give the same failure for both others.

## What survives a permutation?

Read the [exact finite model](../HummblFormalization/CriticalLineExhibit.lean)
alongside its [two admissions](critical-line-exhibit/admitted.json).

### critical-line.endpoint-perm

> At a fixed sample and baseline, permuting a finite list of fixed contributions preserves its endpoint for every associative and commutative combiner. Multiplicities are preserved.

Signature SHA-256 `7c24722d12a2dceffd4aae008ad4bc517298c7ad4d6b2b734d76bfe6d2ec2e98`

**What may change?** Lean starts the right fold with the same baseline at
the same sample. With baseline zero and terms 1 and 2, these operations
isolate two different assumptions.

| Operation on integers | Order [1, 2] | Order [2, 1] | Property missing |
| --- | ---: | ---: | --- |
| Return the left argument | 1 | 2 | Commutativity |
| Twice the sum of the two arguments | 10 | 8 | Associativity |

Either omission permits a counterexample. With ordinary addition, removing
one copy of 1 from [1, 1, 2] also changes the endpoint. Keeping just the set
of terms loses multiplicity.

### critical-line.prefix-witness

> The integer orders [3, -1] and [-1, 3] are permutations. From zero their endpoints agree, and their exact replay sequences are [0, 3, 2] and [0, -1, 2].

Signature SHA-256 `f9cf87218d2a9e0a5a1e29e84f0a697508c48d6b8b8d53f7da1d51b8861277c0`

**Must the intermediate values differ?** In this witness they do. If two
different terms both contribute 1, swapping them leaves the entire sequence
[0, 1, 2] unchanged. This distinction matters when interpreting a replay.

[Gyre’s experiment](https://github.com/hummbl-io/gyre/blob/db607abbf734672ddc1673e5d2638f6e12e6bd76/src/lib/critical-line/experiment.ts)
accumulates floating-point values. Its [scene](https://github.com/hummbl-io/gyre/blob/db607abbf734672ddc1673e5d2638f6e12e6bd76/src/components/critical-line-scene.tsx)
compares sampled endpoints with a tolerance. The exact finite proof gives
no rounding guarantee or conclusion about an infinite series.

## Reproduce and review

With the pinned Lean toolchain available on PATH, run the following at the
repository root. Confirm that the Lean examples ran without skips.

```sh
python -B -m unittest discover -s tests -p test_semantic_pilot.py -v
```

Follow the [earlier review method](semantic-review-2026-09-20.md). For each
ID record the reviewer, revision, definition and premise checked, evidence
for the reading, any conflicting wording, and a verdict of `faithful` or
`concern`. Keep unresolved concerns visible. The manifest status applies to
both statements in each pair.
