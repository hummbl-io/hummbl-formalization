## Summary

<!-- Describe what this PR adds, fixes, or verifies. Reference linked Issue(s) (e.g. Closes #123). -->

## Scope & Epistemic Boundary ("What this is not")

<!-- State plainly what this PR does NOT prove or claim about deployed runtimes, empirical reality, or sibling packages (see MISSION.md and THREAT_MODEL.md). -->

## Changes

- 

## Verification Checklist

Run the applicable gates under the pinned toolchain in `lean-toolchain` before marking ready for review:

- [ ] `lake build` (Init-only targets or full build as applicable) passes with zero `sorry` warnings
- [ ] `python scripts/seed_lab/admit.py` passes (or `--static-only` noted if `.olean`s absent)
- [ ] `python scripts/seed_lab/coverage_check.py` reports `0 unaccounted`
- [ ] `python scripts/check_pins.py` passes
- [ ] `python scripts/docs-layout-check.py --check` passes
- [ ] `python scripts/check_license.py` passes
- [ ] `python -m unittest discover -s tests -v` passes
- [ ] New or updated Python scripts remain stdlib-only with LF line endings

## Frozen Manifest & Claims Integrity (if touching `.lean` or `research/`)

- [ ] Existing frozen statements were NOT mutated in place; new versions allocate a new candidate ID with `parent_ids` (`research/seed-lab/CONTRACT.md`)
- [ ] Every new frozen statement has an exact `statement-identity.v0.2` SHA-256 hash and live `#print axioms` list
- [ ] `research/claims-index.json` prose matches the actual Lean theorem hypotheses and conclusion without overstatement
- [ ] `semantic_review` remains `"pending"` for new statements until independent non-author review
- [ ] Any new Init-only admitted module is covered by `scripts/seed_lab/external_check.py` and `.github/workflows/lean_action_ci.yml`
