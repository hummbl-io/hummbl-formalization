# Synthetic OPF evaluation

**Decision: stop escalation of this configuration.** On the four held-out linear-system trajectories, ordinary affine regression achieved a mean 16-step normalized observation MSE of 0.02146. Learned orthogonal predictive factorization (OPF) reached 1.49750. It improved the mean relative to dense JEPA by 9.50%, with wins on two of five training seeds. The preregistered rule required at least 5% improvement and four wins against every comparator. [Frozen protocol](PROTOCOL.md)

| Estimator | 1-step MSE | 4-step MSE | 16-step MSE | Trainable parameters¹ | Rollout MACs/step² |
| --- | ---: | ---: | ---: | ---: | ---: |
| Affine least squares | 0.012850 | 0.015492 | 0.021456 | 48 | 42 |
| Dense JEPA | 0.050759 | 0.184263 | 1.654615 | 7,992 | 7,120 |
| Unconstrained heads | 0.053522 | 0.200814 | 1.943839 | 8,008 | 7,136 |
| Fixed random orthogonal | 0.048188 | 0.170234 | 1.582724 | 7,992 | 7,136 |
| Learned OPF | 0.047758 | 0.165409 | 1.497500 | 8,008 | 7,136 |

¹ Each neural estimator also fits 30 affine readout coefficients after training and maintains 708 EMA target parameters. The learned basis adds 16 optimized coefficients. The synthetic pilot uses the same reduced network across neural arms. The upstream design's illustrative 12,000-parameter budget was not its training target here.

² Forward matrix multiply-adds per recurrent step include factor synthesis using a precomputed pseudoinverse. Encoder and readout are used at rollout endpoints. Bias additions and nonlinearities are excluded. Each mean uses the same test trajectories across seeds. The affine fit is deterministic, so its five rows repeat one estimate.

| Paired 16-step result | Seed 11 | 23 | 37 | 53 | 71 | Mean difference, OPF minus comparator (95% interval) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Affine | 0.0215 | 0.0215 | 0.0215 | 0.0215 | 0.0215 | +1.4760 [+0.7373, +2.2148] |
| Dense | 1.3604 | 1.4143 | 0.9155 | 2.8209 | 1.7619 | −0.1571 [−1.3693, +1.0551] |
| Unconstrained | 2.0136 | 2.4365 | 1.0341 | 1.2337 | 3.0014 | −0.4463 [−1.1606, +0.2679] |
| Fixed orthogonal | 1.0438 | 2.5202 | 1.0877 | 1.1802 | 2.0818 | −0.0852 [−0.2081, +0.0377] |
| Learned OPF | 1.0213 | 2.3768 | 1.1030 | 1.1324 | 1.8540 | reference |

**Geometry.** The learned analysis matrix had mean condition number 1.029, compared with 1.591 for unconstrained heads. Its smallest held-out coordinate standard deviation across seeds was 0.149. Its maximum measured latent synthesis MSE was below 9 × 10⁻¹⁵. Reconstructing observations from the learned encoder with the affine readout gave mean MSE 0.03153 before any prediction step. These measurements answer different questions about the basis, the encoder and rollout. The real-valued pseudoinverse proposition remains open in this repository's Lean pipeline. No causal or HUMMBL interpretation was assigned to the factors.

## Evidence and replay

Use a separate Python environment with NumPy and PyTorch. The recorded Windows run used Python 3.11.9, NumPy 2.4.6 and PyTorch 2.11.0+cu128 on CPU, one thread. It took 68 seconds after imports. A second complete run took 48 seconds and produced byte-identical predictions and identical metrics. No API calls, accelerators or external training data were used. Run these commands from this directory with a fresh output path.

```sh
python verify.py receipts
python evaluate.py replay
python verify.py replay
```

The repository's Lean dependencies and CI do not require PyTorch. Verify uses NumPy alone. The checked-in results include all validation and test metrics, combined fit-and-evaluation time per arm and seed, input hashes and means used for normalization. The compressed arrays contain held-out normalized observations, controls and all predictions. Verify recomputes 75 test errors, paired intervals and the decision from these arrays. Floating-point results across other library builds or CPUs can vary. [Results](receipts/results.json) · [Predictions](receipts/predictions.npz)

The pinned upstream structural audit produced the same generated-stream SHA-256, `809212a37d7cd2e367111048019773e24f2fa03f0cf46d4538a440567b2fd249`. To reproduce that check at the recorded upstream revision run `python recipes/synthetic-linear-dynamics/run_recipe.py --output audit.json` from the upstream root. The upstream configuration contract informs the split and sample identity checks, the core loss definitions inform target detachment and activity monitoring, and the checkpoint manifests provide artifact identity. Only observations and known controls reach the estimators. [Upstream design contract](https://github.com/Gen-Verse/JEPA-Anything/blob/c6e6c88f3ef75a4ce7acd660d6fa5779d995512c/jepa-anything-skill/references/config-contract.md) · [Core loss definitions](https://github.com/Gen-Verse/JEPA-Anything/blob/c6e6c88f3ef75a4ce7acd660d6fa5779d995512c/jepa-anything-core/src/jepa_anything_core/losses.py) · [Checkpoint manifests](https://github.com/Gen-Verse/JEPA-Anything/blob/c6e6c88f3ef75a4ce7acd660d6fa5779d995512c/checkpoints/README.md)

## Pong provenance

Paper v1 reports single-intervention one-step four-channel MSEs of 0.009541 (dense) and 0.006218 (OPF) over five paired seeds. The released six-step-trained models report 0.00952107 and 0.00682598 on their strict one-step evaluation. These imply reductions of 34.83% and 28.31% respectively. The release evaluator scales image values by 255, filters single interventions by exactly one active target and combination interventions by at least two, averages squared error over all channels and selected transitions within seed, then takes an unweighted mean across five seeds. [Paper §3.3.1](https://arxiv.org/html/2609.20800v1) · [Pinned release report](https://huggingface.co/datasets/Gen-Verse/jepa-anything/blob/9e427c3e0d43bd14e7e7785257cc0b173b43279e/04_CITRIS_Intervention/six_step_one_step/README.md) · [Pinned evaluator](https://huggingface.co/datasets/Gen-Verse/jepa-anything/blob/9e427c3e0d43bd14e7e7785257cc0b173b43279e/04_CITRIS_Intervention/six_step_one_step/test/evaluate.py)

**Protocol equivalence remains unresolved.** The release identifies ten checkpoint objects. To attribute the discrepancy, the figure needs a per-seed mapping to checkpoint hashes and training horizons, hashes of the two input splits, preprocessing and filter settings, and the per-seed scores and transition counts. This study inspected the published evaluator and object identities. It did not run Pong inference. The synthetic decision applies only to the declared linear-system configuration. [Source and checkpoint identities](sources.json)
