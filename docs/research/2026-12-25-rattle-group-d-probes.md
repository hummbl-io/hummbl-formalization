# Rattle / AnTT Group D Read-Only Probes (#16–#18) and Review-Gate Sizing

- **Date:** 2026-12-25
- **Tracking:** `hummbl-io/hummbl-formalization#135`
- **Related:** `docs/proposals/rattle-usecase-catalogue-2026-12-19.md` (Group D, candidates #16–#18), `docs/adr/ADR-0001-rattle-boundary-and-new-work-readiness.md`
- **Upstream inspected (read-only):** `github.com/anthropics/rattle` at `main` SHA `3237c1496bb7566637d2bacf51c67d8c984d4e56` (pushed `2026-12-17T18:59:46Z`)
- **Local surfaces inspected (read-only):** `hummbl-io/hummbl-formalization` at `55ff34a` (`HummblFormalization/GovernanceGateExhibit.lean`, `HummblFormalization/KillSwitchExhibit.lean`), `hummbl-io/agents:scripts/check_bus_review_gate.py`
- **No dependency added:** Zero Rattle/AnTT checkout, toolchain, or CI coupling introduced.

## Executive Verdict

| Probe | Target | Outcome | Decision Impact |
| --- | --- | --- | --- |
| **#16** | AnTT translation spot-check on one `HummblFormalization` Init-only theorem | **Manual translation feasible; automated Lean->AnTT pipeline NOT viable for HUMMBL** | Do not add AnTT as a second checker. Keep Lean 4 + existing multi-kernel pipeline (`leanchecker`, `nanoda`, `sokonanoda`, arena `kernel`). |
| **#17** | `x86-model` standalone Lean 4 build check | **YES — Lean side builds standalone (`packages: []`, zero AnTT coupling)** | `x86-model/x86/lean`, `x86-user/lean`, and `x86-demo` have no AnTT build dependency (`leanprover/lean4:v4.33.1`, one minor behind our `v4.34.1`); `x86-run` requires `x86_64-linux`. Usable strictly as a read-only Lean reference without adopting Rattle. |
| **#18** | `check_bus_review_gate.py` state-machine sizing vs `GovernanceGateExhibit.lean` | **Clean finite-state delta identified (~180–240 LOC Init-only Lean 4)** | `GovernanceGateExhibit.lean` already proves core head-binding, deduplication, non-author/cross-lineage accept, and blocking verdicts. Remaining fleet-gate rules (per-reviewer supersession, `UNVERIFIED` disclosed-reviewer rule, disjoint-pair unknown-author fallback, signed-span parsing) fit a focused Init-only Lean 4 extension — no Rattle/AnTT port needed. |

**Recommendation for `ADR-0001`:** Record **Option A (Reference-only)** and close the Rattle/AnTT evaluation lane per the catalogue stop rule. Keep Lean 4 (`MISSION.md`) as the sole medium.

---

## Probe #16 — AnTT Translation Spot-Check (`HummblFormalization` -> AnTT)

### Primary-Source Findings (`anthropics/rattle@3237c1496bb7566637d2bacf51c67d8c984d4e56`)

Inspected `antt/README.md`, `antt/mathlib/README.md`, and `antt/mathlib/TRUST.md`:

1. **Type theory & ergonomics:** AnTT implements predicative Cartesian cubical type theory (Agda/cooltt-style syntax), with opaque-by-default definitions requiring explicit `unfolding <fn>` blocks and bidirectional type checking (no mutable Lean tactic goal state).
2. **Build & platform constraints:** Requires Linux (`x86_64`), Rust 1.99 nightly (`rust-toolchain.toml`), ~15 min and 9 GiB RAM for `cargo build --release -p antt -p antt-core`; Windows is explicitly untested.
3. **Automated Lean->AnTT translator constraints (`antt/mathlib/README.md`, `TRUST.md`):**
   - Pinned to **Lean `4.35.0`** (incompatible with `hummbl-formalization`'s pinned `leanprover/lean4:v4.34.1`).
   - Targets Mathlib rather than standalone Init-only projects: `TRUST.md` explicitly states *"Of Lean's core and Batteries some two fifths of the theorems are here, and none of `Std`."*
   - Injects extra axioms (`lem`, `ac`, `coded.Choice.eps`) with **no published consistency proof** for AnTT + `lem` + `ac`, plus native Rust numeral arithmetic trusted without definitional comparison.
   - Explicitly disclaims semantic preservation: *"The translated Mathlib statements are different, since nothing proves that they mean the same thing as Lean's."*

### Manual Spot-Translation Sketch (`KillSwitchExhibit.modeLe_refl` & `emergency_denies_all`)

A small, self-contained finite Init-only fragment of `HummblFormalization/KillSwitchExhibit.lean` translates cleanly by hand into AnTT's documented surface syntax (shown as a static syntax check only — **not** executed against `antt`, since no AnTT binary is installed):

```text
-- Illustrative AnTT surface syntax (unexecuted read-only sketch against antt/README.md)
from std.Path use refl, ◌≡◌
from std.Bool use Bool, true, false

data Mode : Type 0 where
  normal          : Mode
  haltNoncritical : Mode
  haltAll         : Mode
  emergency       : Mode

data ActionTier : Type 0 where
  safetyCritical : ActionTier
  readOnly       : ActionTier
  mutating       : ActionTier

actionAllowed : Mode → ActionTier → Bool
actionAllowed normal          _              = true
actionAllowed haltNoncritical mutating       = false
actionAllowed haltNoncritical _              = true
actionAllowed haltAll         safetyCritical = true
actionAllowed haltAll         _              = false
actionAllowed emergency       _              = false

emergency_denies_all : (t : ActionTier) → actionAllowed emergency t ≡ false
unfolding actionAllowed
emergency_denies_all safetyCritical = refl
emergency_denies_all readOnly       = refl
emergency_denies_all mutating       = refl
```

### Verdict for Probe #16

- **Hand-porting** finite exhibits to AnTT is syntactically feasible, **but** duplicates definitions manually (breaking statement-identity binding) and provides less independent assurance than our existing `lean4export` multi-kernel pipeline (`leanchecker` + `nanoda` + `sokonanoda` + arena `kernel`), which re-checks the **exact** Lean kernel terms with zero extra axioms.
- **Automated Lean->AnTT translation** is blocked by toolchain mismatch (`v4.35.0` vs `v4.34.1`), partial `Init`/`Std` coverage, unproved `lem`+`ac` consistency, and lack of statement-equivalence guarantees.

---

## Probe #17 — `x86-model` Standalone Lean 4 Build Check

### Primary-Source Findings (`anthropics/rattle@3237c1496bb7566637d2bacf51c67d8c984d4e56`)

Inspected `x86-model/README.md`, `x86-model/lean-toolchain`, `x86-model/lakefile.lean`, `x86-model/build_all.sh`, and `x86-model/x86/lean/lake-manifest.json`:

1. **Zero AnTT coupling in the Lean build:** `x86-model/lakefile.lean` declares four pure Lake packages (`x86/lean`, `x86-user/lean`, `x86-run`, `x86-demo`). `x86-model/README.md` confirms *"Use `./env.sh ./build_all.sh` to build all Lean and AnTT components, or `lake build` for the Lean ones alone."* `build_all.sh` runs `antt check` strictly as separate post-Lake steps.
2. **Zero external Lean package dependencies:** `x86-model/x86/lean/lake-manifest.json` records `"packages": []` — pure Init/Lean core with no Mathlib dependency.
3. **Toolchain delta:** `x86-model/lean-toolchain` pins `leanprover/lean4:v4.33.1`, one minor release behind `hummbl-formalization`'s `leanprover/lean4:v4.34.1`.
4. **Platform gating:** `x86-model/lakefile.lean` builds `@x86`, `@x86-user`, and `@x86-demo` on any OS and automatically skips `@x86-run` unless `System.Platform.target` is `x86_64-linux` (which additionally needs a C compiler and Linux >= 6.7).
5. **Claim boundary (unchanged):** `x86-model/README.md` reiterates that real-hardware correspondence is *"tested, not proved"* (`x86/docs/CLAIM.md`, `x86-user/docs/CLAIM.md`).

### Verdict for Probe #17

**Positive on standalone Lean buildability**, with no Rattle/AnTT dependency required if HUMMBL ever consults `x86-model` as reference Lean semantics. No action needed now (and no dependency added to `hummbl-formalization`, as `x86-model` targets machine-code verification rather than HUMMBL's governance/epistemic core).

---

## Probe #18 — Review-Gate State Machine Sizing (`check_bus_review_gate.py`)

### Inventory of States and Rules in `hummbl-io/agents:scripts/check_bus_review_gate.py`

Read `check_bus_review_gate.py` (2,709 LOC Python) and compared its decision rules against already-admitted [`HummblFormalization/GovernanceGateExhibit.lean`](../../HummblFormalization/GovernanceGateExhibit.lean):

| Gate Rule / Mechanism | In `check_bus_review_gate.py` | Already in `GovernanceGateExhibit.lean`? | Delta / Proof Burden |
| --- | --- | --- | --- |
| Exact 40-hex head binding & stale-head invalidation | Enforced (`artifact_state == current_head`) | **Yes** (`stale_head_not_valid`, `head_movement_voids_accepts`, `head_movement_blocks_merge`) | Covered |
| Non-author seat check (`reviewer ∉ authors`) | Enforced (explicit `--author`/`--co-author` + committers) | **Yes** (`self_review_not_valid`, per-receipt author seat) | Multi-author set generalization is small (~20 LOC) |
| Cross-lineage independence (`INDEPENDENT` vs `SAME_LINEAGE`) | Enforced (`lineage_counts`, `LINEAGE_MODES = off/warn/enforce`) | **Yes** (`same_lineage_not_valid`) | Covered for strict disjointness |
| Seat deduplication & 2-seat quorum on governance surfaces | Enforced (`--min-approvals 2`, no ballot stuffing) | **Yes** (`acceptSeats_noDup`, `ballot_stuffing_bounded`, `single_seat_cannot_meet_two_quorum`) | Covered |
| Blocking verdicts (`veto`, `changes`, `hold`, P0/P1 findings) | Enforced; a reviewer's later review on the **same head** can supersede their own earlier review | **Partial** (`veto_blocks_merge`, `changes_blocks_merge`, `hold_blocks_merge` treat blockers as permanent on a head) | **Delta 1:** per-reviewer latest-verdict supersession on the same head (~45 LOC) |
| `UNVERIFIED` disclosed-reviewer rule (2026-11-09 operator decision) | Under `enforce`, `UNVERIFIED` counts on governance surfaces iff reviewer lineage is fully disclosed (avoids deadlock on undisclosed author base) while `SAME_LINEAGE` never counts | **No** | **Delta 2:** 3-state `LineageStatus` (`independent | unverified | sameLineage`) + `reviewerDisclosed` flag (~40 LOC) |
| Unknown-author disjoint-pair quorum fallback (`disjoint_pair`, `unknown_author_fallback_applies`) | When `author_models = []` and `author_count = 1`, two reviewers with disjoint non-empty disclosed lineage sets guarantee at least one is independent of the unknown single author lineage | **No** | **Delta 3:** pigeonhole/disjoint-pair soundness theorem (`∀ a, ¬(a ∈ L₁ ∧ a ∈ L₂) → a ∉ L₁ ∨ a ∉ L₂`) + failure witness when `author_count = 2` (~60 LOC) |
| Authorized same-session adversarial lane (`review_lane_authorized=true` vs `lineage-independent`) | Findings/verdicts bind the gate; cannot supply independent approval unless `lineage-independent` with distinct sessions | **No** | **Delta 4:** boolean lane predicate showing blocking authority without approval credit (~35 LOC) |
| Author-model immutability & cutover (`AUTHOR_MODEL_EXPLICIT_FROM`) | Monotone union; explicit `AUTHOR_MODEL` tag prevents passing-mention poisoning | **No** | Out of scope for pure verdict-gate state machine (parser/bus-extraction concern) |
| Ed25519 signature verification & nonce replay (`bus_signing`) | Cryptographic verification of signed span | **No** | Explicitly out of scope for Init-only Lean (cryptographic boundary) |

### Sizing Estimate & Recommendation for Probe #18

- **Total proof burden for Deltas 1–4 in Init-only Lean 4:** ~180–240 LOC (`ReviewGatePolicyExhibit.lean` or extension beside `GovernanceGateExhibit.lean`), **zero Mathlib**, **zero Rattle/AnTT dependency**, checkable by `admit.py` and `external_check.py` in seconds.
- **Most valuable non-trivial theorem in the delta:** Formalizing `disjoint_pair` soundness + its `author_count = 2` counterexample (Delta 3), which directly mechanizes the theorem referenced in `check_bus_review_gate.py`'s docstring (`|A| <= 1` with disjoint reviewer lineage sets `L₁ ∩ L₂ = ∅` implies at least one reviewer is independent of `A`, whereas `|A| = 2` breaks the guarantee).
- **Rattle/AnTT port verdict:** Unnecessary. `check_bus_review_gate.py` is a Python CLI invoking `gh` and HTTP bus endpoints; porting its policy core to Rattle would add an unmaintained compiler + FFI axiom boundary with no benefit over an Init-only Lean 4 exhibit paired with a conformance trace fixture (`tests/conformance/`).

## Claim Boundaries & What This Note Does Not Claim

- No AnTT or `x86-model` build was executed locally in this read-only probe; all upstream findings cite exact files at `anthropics/rattle@3237c1496bb7566637d2bacf51c67d8c984d4e56`.
- Anthropic's upstream benchmarks (>230k Mathlib theorems, 6-minute check time, zlib/LLVM performance) remain unverified here.
- This note records evidence to inform the operator's decision in `ADR-0001`; it does not mutate `ADR-0001`'s `TBD` status without operator sign-off.
