# Semantic review — 2026-09-20

Reviewer: `devin` (non-author; modules were authored under the `feat/gemini/*`
and operator waves — reviewer had no authorship role in any reviewed statement).

Scope: all 44 frozen statements across four manifests —
`research/seed-lab`, `research/transformations`, `research/field-carrier`,
`research/ashby-wg` (new manifest minted in this change).

Method: for each frozen statement, compare three artifacts —

1. the informal claim text in `research/claims-index.json`
   (`bibliography_claim_id` target, allocated in this change),
2. the exact frozen Lean statement text (sha256-frozen),
3. the module header's declared scope and disclaimers.

Verdict per statement: `faithful` (the Lean statement captures the prose
claim at the claim's stated scope) or `concern` (fidelity gap).

## Result: all 44 statements faithful

### Seed Lab (8/8 faithful)

`decompose_compose`, `flatten_collision`, `no_exact_reconstruction`,
`reconstruction_up_to_leafEq`, `fromLeaves_flatten_of_rightSpine`,
`Frontier.preserveShape`, `unpack_pack`, `unpack_pack_leftAssoc` — each
statement matches its claim at the labeled-binary-tree scope. The refutation
(`no_exact_reconstruction`) is genuinely a refutation (negated existential),
not a weakened restatement. `Frontier.preserveShape` remains a frozen Prop
record; its later inhabitation by `preserveShape_inhabited` did not edit the
record — correct claim-freeze behavior.

### Transformations (5/5 faithful)

`C_after_D_node01`, `apply_none_of_not_applicable`, `not_applicable_C_tree`,
`hooks_noncomm`, `Frontier.uninterpreted` — faithful. `hooks_noncomm` proves
non-commutativity of two *total hooks*, not of the C/D letters; the claim
text and the module header both carry that qualifier explicitly, so no
overclaim. `Frontier.uninterpreted` faithfully encodes "P, I, R, S have no
interpretation" as `apply?` returning `none` on every `Value`.

### Field Carrier (26/26 faithful)

All overlay/strictOverlay laws, the row-major reconstruction pair, the bag
collision pair, and `Frontier.noGridFromRowMajor` are faithful at the
`Grid 2 2` scope — and the claims text states that scope.

Two statements warranted closer reading; both hold:

- `recon_rowMajor` — `recon` defaults off-image to `fill 2 2 (0,0)`, which
  is arbitrary but sound: the property `∀ g, recon (rowMajor g) = g` binds
  only the image of `rowMajor`, and the claim text ("a concrete recon
  satisfies recon (rowMajor g) = g for every 2x2 grid g") says exactly that.
  It does *not* claim arbitrary-list reconstruction. Faithful.
- `rowMajor_has_recon` — claims "the ordered-samples obstruction is
  refuted". The statement is `¬ Frontier.noGridFromRowMajor`, proved by
  exhibiting `recon`. Faithful — and the frozen Frontier def is unchanged,
  so the refutation attaches to the original record.

### Ashby–Wissner-Gross (5/5 faithful)

`ashby_law_simple`, `path_entropy_monotone`, `log_order_iso_on_pos_nat`,
`governance_reduces_path_entropy`, `governance_preserves_nonneg_entropy` —
each statement matches its narrowed claim. This module is the fidelity
critical case: the informal aspiration (an Ashby ↔ Wissner-Gross *duality*)
is NOT what is claimed. The claims text and module header both restrict to
(a) a range-membership building block, (b) log monotonicity on positive
naturals, (c) a generic log-order isomorphism on bare ℕ, (d) entropy
reduction under constraint, (e) non-negative entropy under ≥1-path
constraint. The statements prove exactly those. Faithful at the stated
scope; the duality and the HUMMBL complementarity thesis remain
appropriately unclaimed.

## Notes for the record

- Axiom dependencies are now machine-recorded per statement (`axioms`
  field; see `scripts/seed_lab/admit.py` stage 5). Init-only modules: no
  `sorryAx`, no `Classical.choice`; `propext` and `Quot.sound` only.
  Fully axiom-free: `decompose_compose`, `Frontier.preserveShape`,
  `hooks_noncomm`, `Frontier.noGridFromRowMajor`.
- `ashby_law_simple` invokes `Classical.arbitrary` and `causalPathEntropy`
  is `noncomputable` — confirmed post-review: `Classical.choice` on
  `ashby_law_simple`, `propext + Classical.choice + Quot.sound` on the
  four log/entropy theorems (run 2026-09-20, recorded in the manifest).

Verdict: `semantic_review: accepted` applied to all four manifests.
