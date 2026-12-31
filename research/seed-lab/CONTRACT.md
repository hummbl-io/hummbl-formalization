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

Method `statement-identity.v0.2` hashes four UTF-8 fields separated by
one NUL byte. In order, the fields are the version, repository-relative
module path (forward slashes), declaration name within its namespace, and
LF-normalized source text. The last field has no trailing separator. The text covers the complete theorem signature
through its result type, or the complete definition of a frontier proposition.
Admission compares against top-level declarations in the expected namespace.
Ordinary frozen declarations start at column one with indented continuations.

The v0.1 implementation hashed only the recorded text. The v0.2 migration
retains the IDs and proofs and completes the previously truncated
`FieldCarrier.overlay_sample` signature from its existing source.

## Axiom manifest

Each non-Base120 frozen statement records its `axioms` field — the exact set
reported by `#print axioms` under the pinned toolchain. `admit.py` re-derives
the set via `lake env lean` on every run and fails on drift or on any
forbidden axiom (`sorryAx`). `Classical.choice`, `propext`, and
`Quot.sound` are permitted and recorded, not hidden. The checker rejects
manifests that set `axiom_inspection`. Live axiom checks have three explicit
exceptions in `scripts/seed_lab/admit.py`:

1. **Base120 stubs** (`HummblFormalization/Base120_*.lean`, 120 statements)
   omit `axioms` and are always skipped as textual-only (`AXIOM SKIP`),
   including under `--require-all-core`.
2. **Unbuilt optional modules** without compiled artifacts are reported as
   skipped unless selected via `--require-module` or `--require-all-core`.
3. **`--static-only`** runs the source and manifest checks without Lake.

## Bibliography claims

Every statement's `bibliography_claim_id` must resolve to a claim in
`research/claims-index.json` — the informal prose the statement is
asserted to formalize. `TBD` is rejected by `admit.py`.

## Statement metadata fields

In addition to the identity, axiom, and bibliography fields above (`id`,
`name`, `text`, `sha256`, `bibliography_claim_id`, and `axioms`), each frozen
statement record carries `kind`, `formal_result`, `evidence_tier`, and
`claim_nature`. `domain` is optional. Census as of `2026-12-30`,
base `main` `f2a27dcf`: 154 admitted manifests, 555 statements — 552 `theorem`,
3 `frontier`:

- `kind` — `theorem`, or `frontier` for open-frontier proposition records.
- `formal_result` — `proved` | `refuted` | `unresolved` (see Status
  dimensions). Census: `proved` 520, `refuted` 33, `unresolved` 2.
- `domain` — optional subject-domain taxonomy token. Across the 154 admitted
  manifests (555 statements), 125 manifests (167 statements) record `"ARC"`,
  1 manifest (`research/tame-slice/admitted.json`, 4 statements) records
  `"tame-slice"`, and 28 manifests (384 statements, 69.2%) omit `domain`.
  No in-repo or fleet definition of `"ARC"` has been located, and no script
  validates `domain`. Treat it as metadata-not-yet-anchored until a canonical
  definition is supplied.
- `evidence_tier` — uniformly `mechanically_verified` across all 555
  statements (machine-checked by the Lean kernel; not a novelty or model
  claim). For the 2 `unresolved` `frontier` records (`Frontier.preserveShape`
  in `research/seed-lab/admitted.json` and `Frontier.noGridFromRowMajor` in
  `research/field-carrier/admitted.json`), this means the proposition
  definition type-checks, not that it is proved; 1 `frontier` record
  (`Frontier.uninterpreted` in `research/transformations/admitted.json`) is
  `proved`.
- `claim_nature` — uniformly `theory` across all 555 statements (a
  formal/theoretical claim, not an empirical measurement).

`name`, `text`, `sha256`, `bibliography_claim_id`, and `axioms` (subject
to the Base120 stub, unbuilt-module, and `--static-only` exceptions above) are
read/validated by `admit.py`. `id` is used in diagnostic error messages and
is not validated by `admit.py`. `kind`, `formal_result`, `domain`,
`evidence_tier`, and `claim_nature` are recorded but not validated by
`admit.py`.

## Claim freeze

If the statement, definitions, domain, assumptions, or equivalence
relation change, allocate a new candidate id and set `parent_ids`.
Never mutate an existing candidate into a success.

## Allowlist (admitted core)

- Active checking toolchain: `lean-toolchain` (`leanprover/lean4:v4.34.1`, promoted from `leanprover/lean4:v4.34.0-rc2` in PR #57 / commit `ddc3995`, 2026-10-20)
- Historical admission provenance: frozen `research/seed-lab/admitted.json` (and sibling `research/*/admitted.json` manifests) preserve their original `"toolchain": "leanprover/lean4:v4.34.0-rc2"` admission record and frozen statement SHA-256 identities without retroactive rewriting; `scripts/seed_lab/admit.py` re-verifies statements and live `#print axioms` under the active `lean-toolchain`
- Imports in `HummblFormalization/SeedLab.lean`: none (Init only)
- Mathlib (along with repo-level PhysLib and Foundation packages in `lakefile.toml`) is a package dependency of the repo, not of this module
