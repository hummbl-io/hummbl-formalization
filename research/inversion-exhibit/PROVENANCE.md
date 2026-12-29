# Inversion exhibit — provenance and claim texts

Status: ADMITTED (`#51`, commit `41f6d1fe`); `semantic_review: accepted`
(2026-12-02 non-author review by `agy`, bus receipt `bd18f17461104955b805dbc4a128802e`).
Verified on `leanprover/lean4:v4.34.1` (`exit 0`, `#print axioms` exact match to
`admitted.json`, non-vacuous; explicitly excludes IN1 full formalization and
`World → World`). Note: `InversionExhibit` remains intentionally unimported by
`HummblFormalization.lean` / `Base120` until an aggregator decision lands.

Module: `HummblFormalization/InversionExhibit.lean` (Init-only,
no Mathlib, no `sorry`/`axiom`/`partial`/`unsafe`).
Serves: IN-family (Inversion) deepening direction. Candidate tie to
IN1 "Subtractive Thinking" is by analogy (parity bit discarded);
it is not a formalization of IN1.

## Provenance (mined from arXiv math new-listing, 2026-10-07)

Source survey: 20-source preprint sweep run 2026-10-07 across arXiv,
HAL, Zenodo, OSF, viXra, SSRN, ResearchGate, Academia.edu, MPIM, IHÉS,
IMSc, HRI, Numdam, EuDML, GDZ, zbMATH Open, MathSciNet, Google Scholar,
Semantic Scholar, OpenAlex. arXiv math was the only high-frequency
curated feed (2,630 math submissions in 5 days); both papers below were
picked from the 2026-10-07 listing and verified against their abstract
pages the same day.

### Paper 1 — Moore-Penrose direction

| Field | Value |
|---|---|
| arXiv id | [2610.08676](https://arxiv.org/abs/2610.08676) (math.NA; math.RA) |
| Title | Effective computation of Moore-Penrose inverses over fields of rational functions by specializations |
| Author | Juana Sendra |
| Submitted | 2026-10-06 16:58:08 UTC (v1) |
| source_quote (abstract, verbatim) | "a field with an involutory automorphism over which every matrix has Moore-Penrose inverse. We prove that over any such field the Penrose conditions can be solved with linear algebra alone" |
| verified_date | 2026-10-07 |

This paper motivates the question of partial recovery. For functions on
`Nat`, put `h(n) = ⌊n/2⌋` and `g(k) = 2k`. Then `h(g(k)) = k`, which also
gives `h ∘ g ∘ h = h` and `g ∘ h ∘ g = g`. Doubling picks the even preimage.
The Lean examples check the right inverse and show exactly when `g(h(n))`
recovers `n`. A Moore-Penrose matrix inverse is outside the exhibit.

### Paper 2 — exact linearization direction

| Field | Value |
|---|---|
| arXiv id | [2610.08697](https://arxiv.org/abs/2610.08697) (math.OC) |
| Title | On the Exact Linearization of Multi-Input Discrete-Time Flat Systems |
| Authors | Johannes Schrotshamer, Bernd Kolar, Markus Schöberl |
| Submitted | 2026-10-06 17:12:01 UTC (v1) |
| source_quote (abstract, verbatim) | "we show that forward-flat systems can be rendered static feedback linearizable by prolongations of suitably transformed inputs" |
| verified_date | 2026-10-07 |

Use: shape of the claim. Exact linearization is an invertible change of
variables recovering the original system/state. The exhibit realizes
the two-direction recovery with total `encode`/`decode` on `Nat × Bool`.

## Claim texts (claims-index format, for the PR)

Claim IDs follow the existing `seedlab.*` pattern; prefix `inv.*`.

### inv.decode-encode
"On the parity-faithful encoding, decoding after encoding recovers the
input: decode (encode n) = n for every n."
Source: `HummblFormalization/InversionExhibit.lean` (decode_encode) /
this file.

### inv.encode-decode
"Encoding after decoding recovers the pair: encode (decode p) = p for
every quotient/bit pair p. The encoding is invertible in both
directions."
Source: `HummblFormalization/InversionExhibit.lean` (encode_decode) /
this file.

### inv.no-left-inverse-half
"No total function reconstructs every natural from its halved value:
there is no g with g (half n) = n for all n, because 0 and 1 halve to
the same value."
Source: `HummblFormalization/InversionExhibit.lean` (no_left_inverse_half) /
this file.

## Open frontier (recorded, not checked)

- The exhibit checks two particular encodings. The general characterization
  of two-sided invertibility by bijectivity lies outside its scope.
- Doubling chooses the even preimage. Judging that choice optimal would
  require a specified loss function and a criterion for optimality.
- IN1 "Subtractive Thinking" tie is unreviewed; semantic review must
  judge the analogy, per protocol.

## Checks run (2026-10-07)

- `lake build HummblFormalization.InversionExhibit` — see bus STATUS
  receipt for result on this date.
- No tracked files modified; module is not yet imported anywhere.
