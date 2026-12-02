# Lean Kernel Arena Kernel-Renovation (v3.2.0) Readiness & Contribution Spec

- **Date:** 2026-12-02
- **Author:** `agy` (`gemini-4-neon-high`)
- **Status:** `candidate` (readiness & contribution specification; no external PRs pushed without operator approval)
- **Target Repositories:** `hummbl-io/hummbl-formalization` (consumer/mirror) and `leanprover/lean-kernel-arena-beta` (`renovation` branch; upstream preview PR `leanprover/lean-kernel-arena#391`)

---

## 1. Current Baseline (`hummbl-io/hummbl-formalization` on `origin/main`)

| Surface | Observed State | Source |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.34.1` | `lean-toolchain` |
| Export format | `lean4export` v3.1.0 (pinned `c77e795` official checker) | `.github/workflows/lean_action_ci.yml`, `scripts/seed_lab/build_lean4export.sh` |
| Arena test corpus | 199-file archive fetched from immutable GitHub release asset `releases/assets/784632131` (`#69`) | `.github/workflows/lean_action_ci.yml` |
| External checkers | `official` (v4.34.x `kernel`), `nanoda` (Rust), `sokonanoda` (Rust) | `.github/workflows/lean_action_ci.yml`, `scripts/seed_lab/external_check.py` |
| Gated modules | `SeedLab`, `Transformations`, `FieldCarrier`, `AshbyWissnerGross` (+ `CriticalLineExhibit` in `#68` / rebased PR) | `scripts/seed_lab/external_check.py`, `admit.py` (`169` frozen statements) |

**Operational risk noted in `#68`:** While `origin/main` uses immutable GitHub release asset `releases/assets/784632131` (`#69`), `#68` also documented a cold-recovery fallback via upstream Actions artifact `12247744107` (digest `33b658f2ec7a7db27ff361d1eb869d11750a88026ff43c7d97e562f15d154a17`), which expires `2027-01-18`; retain an internal verified mirror for both paths.

---

## 2. Upstream Kernel-Renovation Delta (`leanprover/lean-kernel-arena#391` / `lean-kernel-arena-beta`)

Single-session (`2026-12-02`) GitHub API observations of `leanprover/lean-kernel-arena#391` (`Preview: the arena after the kernel renovation`) and `leanprover/lean-kernel-arena-beta` (`renovation` branch, pushed `2026-12-01T09:02:33Z`):

1. **Export format `3.2.0` (`lean4#16595`, `pr-release-16595-a8ad4db`):**
   - Adds per-inductive flags: `isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`.
   - Drops `isReflexive`.
   - Recursors without large elimination carry no rules.
2. **Corpus restructuring (`renovation/Renovation.lean`, 138 new tests):**
   - Adds `good_inductive` / `bad_inductive` / `patch` tests covering mutual/nested blocks, projections, structure & unit-like eta (`lean4#15371`–`#15374`), `Quot` in `Sort (max 1 u)` (`lean4#15023`), `Acc` without large elimination (`lean4#13851`), and complete level comparison (`levelImax*`).
   - `tests/other/` on `renovation` includes `nat-lit-arith.lean`, `nat-lit-add.yaml`, `nat-lit-add-bad.yaml`, `nat-lit-sub.yaml`, `nat-lit-ble.yaml` (from Reuben's merged upstream PR `#219`), plus `extra-rec`, `orphan-ctor`, `proj-of-prop`, and UTF-8/string/name edge cases.
3. **Checker compatibility cliff:**
   - Only **4 checkers** currently support the `3.2.0` inductive flags in the preview: `official` (`leanchecker` of `lean4#16595`), `con-leche` (`renovation` branch), `con-ron` (`renovation` branch), and `gruszka` (partial, since `0.2.0`).
   - `nanoda` and `sokonanoda` — both used by `hummbl-formalization` in `external_check.py` — are **not** yet in the `3.2.0` compatible set.

---

## 3. High-Leverage Opportunities (Prioritized)

### Opportunity A — Upstream Test Contributions to `leanprover/lean-kernel-arena-beta` (`renovation`)
Reuben's local `lean-kernel-arena` fork (`tests/claim-drift-rejects`, `PR_BODY.txt`) established a clean pattern for **well-formed export tampering tests** (`claim-drift-rhs`, `claim-drift-lhs`, `proof-swap`) that probe post-export statement/proof binding without malformed JSON/index errors (and revealed `nanoda` panicking `rc=101` instead of cleanly rejecting `rc=1`).

In `renovation/`, `bad_inductive ... via wfFlags` tests **inductive flag tampering** (`isImpredicative`, `hasLargeElim`, `hasProjections`, `hasEta`, `isK`). Open gaps explicitly listed in `#391` or absent from `tests/other/` include:
1. **Tampered `3.2.0` declaration/proof binding (`claim-drift` / `proof-swap` ported to `3.2.0`):** Well-formed `3.2.0` exports where `natVal` or declaration `value` indices are edited post-export, verifying that `official`, `con-leche`, `con-ron`, and `gruszka` reject cleanly (`rc=1`) rather than crashing.
2. **`corner-cases/` checker policy tests:** `#391` explicitly leaves `let-value-type-mismatch`, `nested-*`, `positivity-whnf`, `proof-param-swap`, `vanishing-occurrence`, `sparse-name-index`, and `level-index-out-of-order` as unresolved checker-policy open ends.
3. **Level-comparison & `Quot` edge cases (`lean4#15023`, `lean4#15103`):** `#391` notes `renovation/unitLike*` (`lean4#15372`) and `levelImax*` are ahead of the toolchain; small adversarial `Quot` / proof-irrelevance / level-comparison witnesses are high-signal additions.

> **Governance gate:** External PRs to `leanprover/lean-kernel-arena-beta` require explicit operator approval of the exact diff and local verification on the `renovation` toolchain before opening.

### Opportunity B — `hummbl-formalization` Migration & Mirror Checklist (Before Upgrading Past `v4.34.1`)
1. **Do NOT bump `lean-toolchain` past `v4.34.x` prematurely** until `lean4export` + at least one non-official external checker (`con-leche`, `con-ron`, `gruszka`, or an updated `nanoda`/`sokonanoda`) support `3.2.0` inductive flags — otherwise `external_check.py` loses multi-checker diversity.
2. **Retain a verified immutable mirror** of the pinned `v4.34.1` `arena-tests` archive (`sha256: 33b658f2ec7a7db27ff361d1eb869d11750a88026ff43c7d97e562f15d154a17`) in a `hummbl-io` release asset before the `2027-01-18` Actions artifact expiry.
3. **Track `con-leche` / `con-ron` / `gruszka`** as candidate secondary checkers in `external_check.py` when planning the eventual `3.2.0` toolchain jump.
