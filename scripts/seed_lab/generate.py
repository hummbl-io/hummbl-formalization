#!/usr/bin/env python3
"""Deterministic Seed Lab v0.1 candidate enumerator. Stdlib only.

Construction-first grammar: binary trees with leaves in {0,1,2} and at
most 3 nodes (so depth is small). Emits a JSONL manifest. Does not
write Lean and does not contact the network.

Changing a frozen claim requires a new candidate id and parent_ids.
This script never rewrites an existing id in place.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "research" / "seed-lab" / "candidates.jsonl"

SCHEMA = "seed-lab.candidate.v0.1"
GRAMMAR = {
    "carrier": "Tree := leaf Nat | node Tree Tree",
    "labels": [0, 1, 2],
    "max_nodes": 3,
    "mode": "construction-first",
}


def leaves(n: int) -> dict:
    return {"tag": "leaf", "n": n}


def node(l: dict, r: dict) -> dict:
    return {"tag": "node", "left": l, "right": r}


def node_count(t: dict) -> int:
    if t["tag"] == "leaf":
        return 0
    return 1 + node_count(t["left"]) + node_count(t["right"])


def trees(max_nodes: int, labels: list[int]) -> list[dict]:
    out: list[dict] = [leaves(n) for n in labels]
    if max_nodes <= 0:
        return out
    smaller = trees(max_nodes - 1, labels)
    seen = {json.dumps(t, sort_keys=True) for t in out}
    for l in smaller:
        for r in smaller:
            t = node(l, r)
            if node_count(t) <= max_nodes:
                key = json.dumps(t, sort_keys=True)
                if key not in seen:
                    seen.add(key)
                    out.append(t)
    return out


def record(**kwargs) -> dict:
    row = {"schema": SCHEMA, **kwargs}
    return row


def main() -> None:
    ts = trees(GRAMMAR["max_nodes"], GRAMMAR["labels"])
    # Hand-specified family from issue #5, plus grammar size as lineage.
    rows = [
        record(
            id="seed-v0.1-cd-lossless",
            parent_ids=[],
            rule="construction-first:compose-node",
            claim="∀ parts, decompose (compose parts) = some parts",
            formal_result="proved",
            theorem="decompose_compose",
            generation=GRAMMAR,
        ),
        record(
            id="seed-v0.1-cd-flatten-collision",
            parent_ids=["seed-v0.1-cd-lossless"],
            rule="counterexample-first:discard-shape",
            claim="flatten ((0,1),2) = flatten (0,(1,2)) ∧ trees distinct",
            formal_result="proved",
            theorem="flatten_collision",
            generation=GRAMMAR,
        ),
        record(
            id="seed-v0.1-cd-no-exact-reconstruction",
            parent_ids=["seed-v0.1-cd-flatten-collision"],
            rule="counterexample-first:obstruction",
            claim="¬ ∃ r : List Nat → Tree, ∀ t, r (flatten t) = t",
            formal_result="refuted",
            theorem="no_exact_reconstruction",
            note="refutation of exact reconstruction; do not weaken in place",
            generation=GRAMMAR,
        ),
        record(
            id="seed-v0.1-cd-repair-leafEq",
            parent_ids=["seed-v0.1-cd-no-exact-reconstruction"],
            rule="repair:weaken-equivalence",
            claim="fromLeaves recovers flatten t, not t",
            formal_result="proved",
            theorem="reconstruction_up_to_leafEq",
            generation=GRAMMAR,
        ),
        record(
            id="seed-v0.1-cd-repair-rightSpine",
            parent_ids=["seed-v0.1-cd-no-exact-reconstruction"],
            rule="repair:restrict-domain",
            claim="on isRightSpine t, fromLeaves (flatten t) = some t",
            formal_result="proved",
            theorem="fromLeaves_flatten_of_rightSpine",
            generation=GRAMMAR,
        ),
        record(
            id="seed-v0.1-cd-frontier-preserveShape",
            parent_ids=["seed-v0.1-cd-no-exact-reconstruction"],
            rule="repair:preserve-metadata",
            claim="∃ pack/unpack with unpack (pack t) = some t",
            formal_result="unresolved",
            theorem="Frontier.preserveShape",
            note="existential record; concrete inhabitant is a descendant",
            generation=GRAMMAR,
        ),
        record(
            id="seed-v0.1-cd-repair-preserveShape",
            parent_ids=["seed-v0.1-cd-no-exact-reconstruction"],
            rule="repair:preserve-metadata-concrete",
            claim="unpack (pack t) = some t, including leftAssoc (not a right spine)",
            formal_result="proved",
            theorem="unpack_pack",
            generation=GRAMMAR,
        ),
    ]
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with OUT.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(row, sort_keys=True) + "\n")
    print(f"wrote {len(rows)} candidates ({len(ts)} grammar trees enumerated, not padded)")


if __name__ == "__main__":
    main()
