# Seed Lab contract v0.1

Schema version: `seed-lab.contract.v0.1`

A **candidate seed** is a proposed formal experiment. An **admitted seed**
has passed the declared formal checks in `scripts/seed_lab/admit.py`.
“Seed” is project terminology, not a Lean language feature.

## Status dimensions (independent)

```
formal_result:    proved | refuted | unresolved
execution_result: not_run | completed | timeout | elaboration_error | other_error
semantic_review:  pending | accepted | rejected
novelty_review:   unresolved | duplicate | potentially_distinct
```

A timeout is not a refutation. A proof is not a novelty certificate.
`semantic_review` stays `pending` until a non-author review.

## Verified core vs open frontier

- Admitted core: total definitions and theorems in
  `HummblFormalization/SeedLab.lean`. No `sorry`, no `axiom`, no
  `partial` / `unsafe`.
- Open frontier: `Frontier.*` proposition records in the same file.
  Changing a frontier statement creates a new candidate with a parent
  link. It does not rewrite a refutation into a weaker success.

## Statement identity

Method `statement-identity.v0.1`: SHA-256 of UTF-8 bytes of the exact
`theorem` / `def Frontier.` source line(s) plus the module path
`HummblFormalization/SeedLab.lean`. A hash of a name alone is not
identity. Frozen records live in `research/seed-lab/admitted.json`.

## Axiom manifest

Each frozen statement records its `axioms` field — the exact set reported
by `#print axioms` under the pinned toolchain. `admit.py` re-derives the
set via `lake env lean` on every run and fails on drift or on any
forbidden axiom (`sorryAx`). `Classical.choice`, `propext`, and
`Quot.sound` are permitted and recorded, not hidden. A manifest may
declare `axiom_inspection: not_run` only when its module cannot be built
in the checking environment; the skip is printed, never silent.

## Bibliography claims

Every statement's `bibliography_claim_id` must resolve to a claim in
`research/claims-index.json` — the informal prose the statement is
asserted to formalize. `TBD` is rejected by `admit.py`.

## Claim freeze

If the statement, definitions, domain, assumptions, or equivalence
relation change, allocate a new candidate id and set `parent_ids`.
Never mutate an existing candidate into a success.

## Allowlist (admitted core)

- Active checking toolchain: `lean-toolchain` (`leanprover/lean4:v4.34.1`, promoted from `leanprover/lean4:v4.34.0-rc2` in PR #57 / commit `ddc3995`, 2026-10-20)
- Historical admission provenance: frozen `research/seed-lab/admitted.json` (and sibling `research/*/admitted.json` manifests) preserve their original `"toolchain": "leanprover/lean4:v4.34.0-rc2"` admission record and frozen statement SHA-256 identities without retroactive rewriting; `scripts/seed_lab/admit.py` re-verifies statements and live `#print axioms` under the active `lean-toolchain`
- Imports in `HummblFormalization/SeedLab.lean`: none (Init only)
- Mathlib (along with repo-level PhysLib and Foundation packages in `lakefile.toml`) is a package dependency of the repo, not of this module
