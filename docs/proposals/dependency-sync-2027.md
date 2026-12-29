# Keeping formalization, Wolfram and Gyre in sync in 2027

Proposed on 2026-12-28. The first comparison uses formalization `fcd5a0a0`. The checks run locally and in the existing test suite once adopted. Publication, semantic acceptance and compiler upgrades remain separate decisions.

## Decision

Check the shared facts whenever their inputs change. Keep the formal statement, the computation, the teaching example and the human interpretation independently identifiable. Each can change on a different schedule.

The Hexad illustrates the distinction. The formalization theorem `hexadCycle_covers_all` says each family occurs. All 720 permutations of six distinct families pass that test. Only one matches the SF-008 default **P → IN → CO → DE → RE → SY**. Wolfram now has a local Lean equality for that exact order. The checker reads the [actual cycle](../../HummblFormalization/TransformationAlgebra.lean) and the vendored default. The [bonding rules](../../HummblFormalization/Base120/BondingRules.lean) separately permit a DE → CO transition. That edge remains valid.

| When this changes | Check these consumers | Evidence for the refresh |
| --- | --- | --- |
| Any library module, admission, claim wording, statement identity function or license | Gyre library and the affected exhibit or lesson. Check Wolfram applicability by shared definition or explicit claim link. | Compare Lean text, ID, source hash, claim and review status. Replay each affected proof. |
| FieldCarrier, CriticalLineExhibit or SeedLab | Gyre room panels | Regenerate all three at the library pin. Review scope, exclusions, URLs, waivers and identity versions. |
| Base120 model registry or operator source | Gyre lessons and Wolfram vocabulary | Check all 120 operator links, the content digest and the reviewed model order. |
| Agents' Lean lexicon or the Hexad order | Wolfram vendor snapshot, formalization and Gyre | Match the upstream tree, regenerate the pin, prove the default, reject a swap and rerun the Wolfram tests. |
| Kill switch and cost governor fixture | OSS and production | Replay the Lean emitter and compare both consumer copies. |
| Numeral vectors | Crosswalk | Replay the emitter and compare the copied vectors. |
| Other fixtures or emitters | Review consumers before adding a mapping | Window, wave 2 and idempotency currently have local tests. The report makes no claim of external parity for them. |
| Toolchain or package lock | Every affected replay and generator | Compare the same statements on both pins, inventory changes in axioms or results, and retain the previous pin for rollback. |

Wolfram obtains its Lean vocabulary from `agents/formal/base120`. It has no direct Lake dependency on this repository. Its 15 exact claims include four with local Lean links. The five real-valued examples are separate. Equal numbers, similar model IDs and shared words are insufficient grounds to join two claims. For example, 120 operators and 120 circular arrangements of six distinct objects count different things.

## How to check a change

Run from the formalization root with Python 3.11 or later. The checker uses the standard library, the existing [statement identity code](../../scripts/seed_lab/statement_identity.py) and local Git objects. It does not fetch repositories or execute their code.

```sh
python -B -m unittest discover -s tests -p test_downstream.py
python -B scripts/check_downstream.py --source-only
python -B scripts/seed_lab/admit.py --static-only
```

The [existing workflow](../../.github/workflows/lean_action_ci.yml) discovers the new tests. They compare grouped source fingerprints to [the review baseline](../../research/downstream.json). LF and CRLF compare equally for shared source and fixture content. The source-only report has no consumer results. Private inputs stay off public runners.

The source tests include a direct Lean equality check on the fully qualified Hexad cycle when Lean is available. The static checks recognize the current declaration and import layouts. Review intentional format changes before adopting a new baseline. For Gyre, check the two actual viewer constants, the complete selected module and manifest sets, and the license at the pin. For Wolfram, check the generated registry entries, active definitions, titles and exact proof links for the two shared claims. The arithmetic certificate evaluates 6! to 720. Counting permutations and specifying the default are separate claims.

For a full comparison supply two working directories and five local Git directories with full commit IDs. This example uses shell variables for the selected inputs. Check each revision against its intended upstream before a release.

```sh
python -B scripts/check_downstream.py \
  --gyre "$GYRE" --wolfram "$WOLFRAM" \
  --agents "$AGENTS" "$AGENTS_SHA" --base120 "$BASE120" "$BASE120_SHA" \
  --oss "$OSS" "$OSS_SHA" --production "$PRODUCTION" "$PRODUCTION_SHA" \
  --crosswalk "$CROSSWALK" "$CROSSWALK_SHA"
```

The full command requires every input. It reads local edits in formalization, Gyre and Wolfram, and immutable Git objects in the other five repositories. It verifies the consumed sources against the Gyre pin so a documentation-only commit can reuse that pin. If a source file changes, commit it through the usual review process before repinning the exhibits. A pinned comparison establishes compatibility with the supplied inputs only. Rerun it on relevant downstream changes as well.

1. Inspect `review_required` and the diff. A changed group or a failed check returns nonzero. A mismatch can stop the full run early. Use `--source-only` for the list of affected groups.
2. Rebuild the affected artifacts using each repository's own tools. In Gyre run the library indexer in comparison mode, the room generator on a clean, pinned checkout, the Node tests and `scripts/verify-proofs.py`. In Wolfram run `lake build HummblLadder` from `lean/` and the offline Python suite at the root. For fixture changes rerun the Lean emitters and consumer tests.
3. Record before and after revisions, results, remaining uncertainty and any consumer still pinned to the earlier version. A mismatch stays visible until reviewed. For a framing change, inspect the human-facing scope text before accepting the new room digest.
4. Use `--show-inputs` to print a candidate baseline. Compare it with the tracked JSON and update the affected entries after review. Rerun both scopes. Refreshing hashes alone supplies no evidence of compatibility. Roll back a failed refresh by restoring the previous set of reviewed inputs and generated artifacts together.

The checker is read-only. The automatic portion is the public source comparison. Full consumer verification is an explicit local step. No cross-repository writes, scheduled refreshes, credentials or live API calls are required.

## Reading the evidence

Add `--ledger` to either audit command for a JSON row per statement. Keep its manifest, name, declaration text, identity version, digest, bibliography claim and evidence tier together. The admission toolchain and imports describe the historical record. The current toolchain and source imports describe what a fresh run will use. A statement identity covers its declaration according to the recorded scheme. A proof-body change still triggers the source comparison.

Each row preserves `formal_result`, `semantic_review`, review reference, any waiver and any recorded axiom list. The field `computational_evidence` starts as null. A future link needs a named expression and version, its domain and assumptions, the precise statement ID and digest, the evaluation method and a reviewed explanation of why the two correspond. A changed digest reopens that comparison. Keep application-level hypotheses and empirical results separate.

At the initial pin, the 555 recorded declarations comprise 552 theorems and three proposition definitions. Frozen result labels total 520 proved, 33 refuted and two unresolved. Semantic review is accepted for 47 and pending for 508. The 120 Base120 constructor theorems distinguish constructors. They leave the meaning and effectiveness of the named principles open. Gyre's 365 teaching theorems have their own replay and stay out of the 555 total.

Preserve both historical `unresolved` records and show their subsequent resolutions separately. [SeedLab](../../HummblFormalization/SeedLab.lean) proves `Frontier.preserveShape` with `preserveShape_inhabited`. [FieldCarrier](../../HummblFormalization/FieldCarrier.lean) refutes `Frontier.noGridFromRowMajor` with `rowMajor_has_recon`. [Transformations](../../HummblFormalization/Transformations.lean) supplies `uninterpreted_holds` for its third definition. Check the types and axioms of the proof declarations themselves. Only `rowMajor_has_recon` already has a separate admission in this ledger.

For a replay of a specific release, record a candidate digest independently. Bind the ledger, all three Git bases, changed files, verification code and input baseline to it. Check them before and after the run. Keep the original baseline for that replay even if a later revision has an approved baseline of its own.

One import difference is expected. [Ashby–Wissner-Gross](../../HummblFormalization/AshbyWissnerGross.lean) uses `Mathlib.Basic.Real.Basic`. Its [original admission](../../research/ashby-wg/admitted.json) lists `Mathlib.Data.Real.Basic`. Commit `ddc3995` moved the source to the replacement. The old Mathlib module re-exports that module at the pinned revision. The report ignores explicit versus implicit `Init` when listing import differences.

## 2027 checkpoints

The [semantic review pilot](semantic-review-2027.md) checks how accurately
claims, comments and consumer text describe the mathematics. The comparisons
below separately check whether consumers use the intended revisions.

- **Q1** — Apply the comparison to the next shared change. Record the exact inputs and outcomes. Start with the Hexad example and a deliberate CO/DE swap. Treat a stale room or a promoted status as a failed refresh.
- **Q2** — Pilot one reviewed computational link where both sides really do count the same thing. Test a counterexample with a different domain. Require that the valid correspondence survives and the false one is rejected. If none of the 15 exact claims qualifies, leave the field empty.
- **Q3** — Compare candidate tools on two named problems. Add a dependency only if it finds a missed error or makes an existing check materially easier to reproduce.
- **Q4** — Rehearse one compiler upgrade on isolated pins and one rollback. Compare proof results, axiom sets, presentation, replay time and reproducibility. Review the list of consumers again.

Keep [Lean 4.34.1 and its package lock](../../research/PINS.md) for formalization and the current Gyre replay. Wolfram uses 4.36.0 locally. Treat the [unification proposal](lean-toolchain-unification-policy.md) as a migration target. Retain Mathlib, PhysLib and Foundation where imported. Keep Init-only checks small. Continue to use the existing independent kernel checks in CI. The [symbolic bridge](../architecture/WOLFRAM_LEAN_BRIDGE_POC.md) remains experimental.

### Optional tools

**First trial** — Compare an exact integer with its rounded representation. At `2^53 + 1`, Julia 1.12.7 BigInt, Python integers, SymPy 1.14.0 and mpmath 1.3.0 at 40 decimal digits returned 9007199254740993. Julia Float64 and NumPy 2.5.4 float64 converted back to 9007199254740992. This is a useful negative control for an oracle comparison. The [Julia numeric types guide](https://docs.julialang.org/en/v1/manual/integers-and-floating-point-numbers/) explains the representations. Keep Julia optional. Try [SageMath](https://doc.sagemath.org/html/en/tutorial/tour_algebra.html) when a specific exact algebra problem warrants a second implementation.

**Second trial** — Python enumeration of the six-family permutations found 719 orders that differ from the default and 360 with DE before CO. Use [Z3](https://microsoft.github.io/z3guide/docs/logic/propositional-logic/) and [cvc5](https://cvc5.github.io/docs/latest/examples/quickstart.html) on the same file when available. The following small SMT-LIB example isolates just the two middle positions. Index 2 is the third position. Expect `sat` for a swap, then `unsat` once CO is fixed in position 2.

```smt2
(set-logic QF_LIA)
(declare-const co Int)
(declare-const de Int)
(assert (and (<= 2 co) (<= co 3) (<= 2 de) (<= de 3) (distinct co de)))
(assert (< de co))
(check-sat)
(assert (= co 2))
(check-sat)
(exit)
```

These are expected solver results. The initial run used enumeration. No solver or SageMath result is claimed. Keep solver findings as counterexample candidates until independently checked against the intended definitions.
