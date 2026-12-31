# Provenance Ledger — Hamlet Commission Exhibit

Source specification: [`docs/architecture/HAMLET_COMMISSION_PILOT_SPEC.md`](../../docs/architecture/HAMLET_COMMISSION_PILOT_SPEC.md) (v0.4, 2026-12-11; owner-approved v0.1–v0.3, v0.4 references-only addition).
Formalized module: [`HummblFormalization/HamletCommissionExhibit.lean`](../../HummblFormalization/HamletCommissionExhibit.lean).
Admission manifest: [`admitted.json`](admitted.json).

## Text of Record (Section 2.1)

| Field | Value |
| --- | --- |
| Primary text | Project Gutenberg eBook #1524, *Hamlet* |
| Retrieved | 2026-12-11, `https://www.gutenberg.org/cache/epub/1524/pg1524.txt` |
| SHA-256 | `31584c19795779431b5933499a45b9cecb03e8c246b6ea7e245a2b6d65e8e784` |
| Cross-check text | Project Gutenberg eBook #2265 (old-spelling), SHA-256 `bd76be6c0fcc7d3b511729ddebb6cf121a517e14016db4b4b1f1e4f6f24445b3` |
| Excluded passage | Act 3.4 ("There's letters seal'd", #1524 lines 4255–4259) — absent from #2265; no theorem depends on it |

Full Gutenberg texts are not committed in this repository; only hashes, line numbers, and short quotations are recorded.

## Evidence Ledger (Section 2.3)

| ID | Fact | Where | #1524 Lines | Tags |
| --- | --- | --- | --- | --- |
| E1 | Claudius's "sovereign process" to England calls for Hamlet's death | Act 4.3 | 4554–4556 | enacted, textual |
| E2 | Hamlet unsealed the commission and read an order for his own death | Act 5.2 | 6002–6010 | reported, textual |
| E3 | Hamlet offers Horatio "the commission" to read | Act 5.2 | 6016 | enacted, textual |
| E4 | Hamlet wrote a replacement ordering the bearers' deaths | Act 5.2 | 6026, 6037–6046 | reported, textual |
| E5 | He sealed it with a signet matching the Danish seal | Act 5.2 | 6053–6056 | reported, textual |
| E6 | The swap went unnoticed | Act 5.2 | 6057 | reported, textual |
| E7 | England reports Rosencrantz and Guildenstern dead by the King's "commandment" | Act 5.2 | 6678–6679 | enacted as a report, textual |
| E8 | Horatio says the King "never gave commandment for their death" | Act 5.2 | 6685 | enacted, textual |
| E9 | Claudius learns of Hamlet's return from a letter that does not mention the swap | Act 4.7 | 5186, 5203–5207 | enacted, textual |
| E10 | Claudius asks whether the letter is "some abuse", then recognizes the handwriting | Act 4.7 | 5210, 5216 | enacted, textual |
| E11 | England inspected the packet before acting | Model assumption | none | absent, interpretive |
| E12 | Counterfactual world in which Claudius really ordered the bearers' deaths (`genuine`) | Counterfactual | none | absent, counterfactual |

## Assumptions & Rival Readings (Sections 3.4–3.5)

- **A1** (binary seal + matching signet produces valid seal): underpins H3 and H4.
- **A2** (`issued` is append-only; no revocation): underpins H5 and H7.
- **A3** (Hamlet's report of the swap is accurate): underpins H2 as a play witness; general theorems H1/H3/H5/H7 do not depend on A3.
- **A4/A6** (England's observation is `seen england` after `inspect england`): underpins H4.
- **A7** (`approve` and `sameStep` read the issuer's record accurately): underpins H5 and H7.
- **Bearers' complicity** (rival reading): excluded by construction — no theorem inspects `seen bearers`.

## Build-Gate Recheck (Section 6 & Section 7)

Rechecked at `hummbl-io/hummbl-formalization` `origin/main` `55ff34a`:
- `statement-identity.v0.2` and `admit.py` (#86) are merged on `main`.
- `PerspectiveExhibit` (#81) and `GovernanceComposeExhibit` / `GovernanceGateExhibit` (#82) are merged on `main` and reused directly by `HamletCommissionExhibit.lean` per Section 4.4.
- `lean-toolchain` remains `leanprover/lean4:v4.34.1`.
- Stop conditions (Section 1.5): verified not triggered (H1 and H3 are distinct from existing `main` theorems; H5 and H7 guard single transitions rather than assuming history-wide conclusions).
