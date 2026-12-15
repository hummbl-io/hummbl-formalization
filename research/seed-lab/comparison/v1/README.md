# Seed Lab offline comparison

The two fixed-response arms reproduced the same results for all three paired seeds. This validates the replay harness. The effect of Base120 guidance on a live proposer remains unmeasured.

| Measure | Per arm and seed |
| --- | ---: |
| Proposal opportunities | 6 |
| Formally proved proposals | 3 |
| Out-of-grammar responses with retained counterexample | 1 |
| Stale receipts rejected before Lean | 1 |
| Failed elaborations with unresolved claim | 1 |
| Distinct validation fingerprints with positive savings | 2 |
| Bytes saved by the selected rule on 42 holdout trees | 80 |

The literal baseline and both three-leaf rules passed. On the 14 validation shapes each three-leaf rule saved 24 bytes and produced its own fingerprint. The predeclared tie-break selected left3. Across the 42 holdout shapes its representation used 844 bytes versus 924 for the literal encoding for each seed. The labels differ by seed and have the same varint widths in these runs. Guided-minus-generic differences for useful fingerprints and held-out savings were zero at seeds 11, 23 and 37, with ranges [0, 0]. Each pair received the same six prerecorded responses. There were zero proposer calls, zero model tokens and zero model charges.

Lean checked exact reconstruction for every finite Nat-labelled tree and rejection when the label count differs from the expanded shape's leaf count. Each successful candidate and the shared malformed-input theorem reported only propext. Semantic review is pending and novelty review is unresolved for all new candidates. The sampled encoding fingerprints record one observable difference. The source theorem and existing claim IDs for the tree pilot remain in their original module and manifest.

## Replay

Install Python 3.9 or later and the Lean toolchain from the repository pin. From the repository root, choose a new archive path. The driver builds the pilot and the reviewed codec in a new temporary directory and runs the inspected fixture probes. It downloads no dependencies. On PowerShell:

```powershell
python -B scripts/seed_lab/test_compare.py
$freeze = python -B scripts/seed_lab/compare.py prepare ./codec-replay
if ($LASTEXITCODE) { throw 'Preparation failed' }
python -B scripts/seed_lab/compare.py finish ./codec-replay --freeze $freeze
```

On Linux or macOS:

```sh
set -eu
python3 -B scripts/seed_lab/test_compare.py
freeze=$(python3 -B scripts/seed_lab/compare.py prepare ./codec-replay)
python3 -B scripts/seed_lab/compare.py finish ./codec-replay --freeze "$freeze"
```

Preparation writes selection.json with all 36 attempts, proofs, rejection reasons, exact queries, outputs, exit codes and verifier durations. Its printed digest commits to the six selected artifacts, inputs, validation results and evaluator. Finish checks that digest before it opens the holdout. It exclusively creates holdout-start.json to account for an interrupted or concurrent reveal, then writes holdout.json with the six final measurements. Store the printed digest separately when handing off a selection. Changing the digest, inputs or selection invalidates that handoff. The driver assumes a trusted evaluator directory; a future proposer receives no access to it.

The two gzip-compressed JSON files in receipts/ preserve the selection and final output of the recorded run. Command logs are indexed within their own file. Each arm has its own proposal and measurement history. Command durations vary between replays and change the selection file digest. Compare the frozen claim IDs, outcomes, fingerprints, byte counts and paired differences to reproduce the result.

Windows and Ubuntu produced identical attempt records, selections and final measurements. The uncompressed Windows selection SHA-256 is `018d811f5e979f94bf97ff8a86d14dd7bd095af1c6903f57a7515bd1d5ddbdb5`. The corresponding holdout SHA-256 is `2dbc7394a48e85df5c2437de4890a1eee19fbaa3ecb8fbe339ae1ddcd340bcbc`.

[Preregistered protocol](PROTOCOL.md) · [Prior pilot verification](baseline.json) · [Next bounded live comparison](LIVE.md)
