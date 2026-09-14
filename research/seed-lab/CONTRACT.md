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

## Claim freeze

If the statement, definitions, domain, assumptions, or equivalence
relation change, allocate a new candidate id and set `parent_ids`.
Never mutate an existing candidate into a success.

## Allowlist (admitted core)

- Lean toolchain: `lean-toolchain` (`leanprover/lean4:v4.34.0-rc2`)
- Imports in `HummblFormalization/SeedLab.lean`: none (Init only)
- Mathlib is a package dependency of the repo, not of this module
