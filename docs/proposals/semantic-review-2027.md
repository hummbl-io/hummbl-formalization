# Semantic review pilot for 2027

Proposed December 28, 2026. Start with one question a reader can test. When
two disturbances can use the same action, what justifies saying that a
regulator needs two different responses?

## Two complete manifests for Q1

The [finite regulator](../../research/ashby-finite-variety/admitted.json)
and [Critical Line](../../research/critical-line-exhibit/admitted.json)
manifests each contain two pending statements at `d4d14def`. The first
tests a missing assumption. The second tests what survives a change of
order in a Gyre lesson. The following checks give the reviewer concrete
ways to challenge the wording. All four decisions remain pending.

| Statement ID | What to check | Test the boundary |
| --- | --- | --- |
| `ashby-finite.fin-pigeonhole` | Every map from d inputs to k outputs has a collision when k < d. | At d = k = 2, the identity map has none. A collision by itself says nothing about failing to reach a target. |
| `ashby-finite.requisite-variety-lower-bound` | An injective assignment requires d ≤ k. Why must distinct disturbances get distinct actions? | The [finite examples](../../HummblFormalization/AshbyFiniteVariety.lean) derive the bound when every disturbance is handled and each action reaches the target for at most one disturbance. Remove separation and one action can succeed twice. Remove success and no action need work. |
| `critical-line.endpoint-perm` | Check the fixed sample, baseline, term values, finite permutation with multiplicities, associativity and commutativity. | Starting with the empty string, concatenating “a” and “b” in opposite orders gives different endpoints. Floating-point sums also need separate error analysis. |
| `critical-line.prefix-witness` | From zero, [the two integer lists](../../HummblFormalization/CriticalLineExhibit.lean) end at 2. | Their paths are [0, 3, 2] and [0, −1, 2]. The middle values differ. An infinite series or a rendered trajectory needs separate evidence. |

## Review a statement

1. Record the repository and revision, manifest, ID, identity version and
   statement digest. Use the [ledger](../../scripts/check_downstream.py)
   to locate the text, source module, imports and indexed claim. Read the
   definitions and hypotheses in the source.
2. Follow the [earlier review](../../research/semantic-review-2026-09-20.md).
   Compare the claim with the exact Lean statement and module header. Also
   read nearby comments and the corresponding lesson or public explanation
   at its own revision. Record any stronger wording separately.
3. Give a concrete example inside the domain. Remove one condition or
   change a quantifier and try to break the stronger reading. Explain why
   the example applies. State what an empirical claim would still require.
4. Record `faithful` or `concern` per ID with the evidence and reviewer.
   Keep an unexamined ID pending. A manifest supplies one review status to
   all its rows. Review every ID before proposing a status change through
   the [non-author process](../../research/seed-lab/CONTRACT.md). Keep a
   corrected explanation separate from changes to a frozen proposition.
5. Recheck a changed definition, premise, comment or lesson even if the
   statement digest is unchanged. Use the [consumer comparison](dependency-sync-2027.md)
   to identify affected snapshots. Keep prior reviews tied to their revisions.

For each review, capture a row like this in the review record.

| Revision and ID | Claim and digest | Required assumptions | Example and counterexample | Consumer revision and wording | Reviewer, evidence and verdict |
| --- | --- | --- | --- | --- | --- |
| | | | | | |

## Recheck two existing explanations

- [Halving](../../HummblFormalization/InversionExhibit.lean) has no left
  inverse on natural numbers. Doubling gives a right inverse. In the source
  viewer, check that the reader can see why parity matters. Gyre’s circle
  inversion is a different operation.
- [A fixed target](../../HummblFormalization/AshbyWissnerGross.lean) can be
  reached by a constant regulator against every disturbance. Compare this
  model with the [finite bound](../../HummblFormalization/AshbyFiniteVariety.lean)
  and the stronger disturbance separation in [SystemsExhibit](../../HummblFormalization/SystemsExhibit.lean).
  Check that references to log monotonicity do not imply a dynamical theory.

These checks leave the existing admissions intact. Run the Lean examples
with the repository’s pinned dependencies installed.

```sh
lake build HummblFormalization.InversionExhibit HummblFormalization.AshbyFiniteVariety HummblFormalization.AshbyWissnerGross HummblFormalization.CriticalLineExhibit
python -B scripts/seed_lab/admit.py
python -B scripts/check_downstream.py --source-only --ledger
```

## Work after the pilot

The baseline at `d4d14def` contains 47 accepted statements in five manifests
and 508 pending in 149 manifests. The pending groups below are disjoint.

| Pending work | Statements | Manifests |
| --- | ---: | ---: |
| Q1 pilot | 4 | 2 |
| IN8, P15, RE1 and SY7 | 52 | 4 |
| Base120 constructor distinctions | 120 | 120 |
| Other exhibits and modules | 332 | 23 |

In Q2, use the [deepening protocol](../protocols/BASE120_DEEPENING_PROTOCOL.md)
one model at a time, starting with the most reused claims. In Q3, sample
the [constructor proofs](../protocols/BASE120_REVIEW_PROTOCOL.md) separately.
Distinguishing two constructors gives no evidence that a named heuristic
works in practice. Prioritize the other exhibits by public exposure and the
consequences of a misleading claim. In Q4, repeat the pilot on the then-current
pins. Report IDs reviewed, outstanding concerns, wording corrected and IDs
still pending. Keep revised definitions from parallel work tied to their own
revisions until the claim comparison is repeated.

## Reproduce the counts

Run from the repository root on the revision under review. The checks
below read the same records as the consumer comparison.

```python
from collections import defaultdict
from scripts.check_downstream import ledger

groups = defaultdict(list)
for row in ledger().values():
    name = row["manifest"].split("/")[1]
    group = row["semantic_review"]
    if group == "pending":
        if name in {"ashby-finite-variety", "critical-line-exhibit"}:
            group = "pilot"
        elif name in {"semantics-in8", "semantics-p15", "semantics-re1", "semantics-sy7"}:
            group = "depth"
        elif "/Base120_" in row["module"]:
            group = "constructors"
        else:
            group = "other pending"
    groups[group].append(row["manifest"])
for group, names in sorted(groups.items()):
    print(group, len(names), "statements in", len(set(names)), "manifests")
```
