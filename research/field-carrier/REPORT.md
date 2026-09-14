# Field carrier candidate (#18)

`semantic_review`: **pending** (waiver of #9 start-gate recorded on the issue;
this is not #9 accepted).

Module: `HummblFormalization/FieldCarrier.lean` (Init only).
Parent seed: `seed-v0.1-cd-lossless`. Does not edit v0.1 tree theorems.

## Object

Finite `Grid w h` of `Option (Int × Int)`. `sample` reads a cell.
`overlay` is `some` iff widths and heights match; later `some` wins;
holes stay `none`.

## Checked

- Equal 2×2 overlay is `some` and prefers `b` at `(0,0)`
- 2×2 vs 2×3 overlay is `none`

## Open

`Frontier.noGridFromRowMajor` — reconstruction from `rowMajor` samples.
Not proved. Distinct from tree `no_exact_reconstruction`.

## Not

Systems in full, Navier–Stokes, Riemann, `World`, Gyre/Eddy as a proof.
