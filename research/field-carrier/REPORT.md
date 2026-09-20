# Field carrier candidate (#18)

`semantic_review`: **accepted** — `research/semantic-review-2026-09-20.md`
(non-author review; the earlier #9 start-gate waiver is superseded).

Module: `HummblFormalization/FieldCarrier.lean` (Init only).
Parent seed: `seed-v0.1-cd-lossless`. Does not edit v0.1 tree theorems.

## Object

Finite `Grid w h` of `Option (Int × Int)`. `sample` reads a cell.
`overlay` is `some` iff widths and heights match; later `some` wins;
holes stay `none`.

## Checked

- Equal 2×2 overlay is `some` and prefers `b` at `(0,0)`
- 2×2 vs 2×3 overlay is `none`
- Later-wins overlay is not commutative on two different total fills

## Open / follow-on (#21)

`Frontier.noGridFromRowMajor` **def text unchanged**. Ordered `rowMajor`
keeps `Fin` identity, so reconstruction exists:

- `ofRowMajor [] = none` (no invented grid for a bad list)
- `recon (rowMajor g) = g`
- `¬ Frontier.noGridFromRowMajor` (refutation, new candidate id)

Later-wins overlay is not commutative (`overlay_later_not_comm`).

## Follow-on (#23)

Forgetting `Fin` order (`bag` = sorted `rowMajor`) loses cells:

- `gAB ≠ gBA` but `bag gAB = bag gBA`
- `¬ ∃ r, ∀ g, r (bag g) = g`

`recon_rowMajor` is unchanged. This is the field analogue of tree flatten.

## Follow-on (#25)

Later-wins overlay on `Grid 2 2` is associative (`overlay_assoc`).
Pointwise: `overlay_sample` is later-wins. Not Systems composition.

## Follow-on (#27)

All-`none` grid `holes` is a two-sided unit:
`overlay a holes = some a` and `overlay holes a = some a`.
Not a Lean `Monoid` instance and not an empty-canvas theorem.

## Follow-on (#29)

`overlay a a = some a` (`overlay_idem`). Not a Mathlib idempotent-semigroup instance.

## Follow-on (#31)

`holes` is the unique left unit and unique right unit of overlay
(`overlay_left_unit_unique`, `overlay_right_unit_unique`).

## Follow-on (#33)

`strictOverlay` is `none` when any cell has two different `some`s.
With no conflict it equals `overlay`. Later-wins `overlay` is unchanged.

## Follow-on (#35)

`strictOverlay` has the same `holes` unit and is idempotent.

## Follow-on (#37)

`holes` is the unique left/right unit of `strictOverlay`.

## Follow-on (#39)

`strictOverlay` is associative on `Grid 2 2` (`strictOverlay_assoc`).
Proved, not refuted. Conflict on one pair forces conflict on the composed pair.

## Not

Systems in full, Navier–Stokes, Riemann, `World`, Gyre/Eddy as a proof.
