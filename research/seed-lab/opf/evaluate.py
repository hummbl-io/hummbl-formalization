"""Run the frozen synthetic experiment using a local CPU and an empty output path."""

import argparse
import copy
import hashlib
import json
import math
import os
import platform
import random
import struct
import time
from pathlib import Path

for variable in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
import torch
from torch import nn

HERE = Path(__file__).resolve().parent
SEEDS = (11, 23, 37, 53, 71)
ARMS = ("linear", "dense", "free", "fixed", "opf")
HORIZONS = (1, 4, 16)


def generate(recipe):
    system = recipe["system"]
    spec = recipe["data"]
    transition = system["transition"]
    rng = random.Random(recipe["provenance"]["seed"])
    observations, controls = [], []
    fingerprint = hashlib.sha256(b"jepa-anything.synthetic-linear-dynamics/v1\0")
    for trajectory in range(spec["trajectory_count"]):
        phase = rng.uniform(-math.pi, math.pi)
        state = [rng.gauss(0.0, 0.6) for _ in range(system["state_dim"])]
        obs, actions = [], []
        for step in range(spec["steps_per_trajectory"]):
            action = 0.7 * math.sin(0.11 * step + phase) + 0.2 * math.cos(0.037 * step)
            observed = [
                sum(a * x for a, x in zip(row, state))
                + rng.gauss(0, system["observation"]["noise_std"])
                for row in system["observation"]["matrix"]
            ]
            fingerprint.update(
                struct.pack(">II11d", trajectory, step, *state, action, *observed)
            )
            obs.append(observed)
            actions.append([action])
            state = [
                sum(a * x for a, x in zip(row, state))
                + b[0] * action
                + rng.gauss(0, transition["process_noise_std"])
                for row, b in zip(
                    transition["state_matrix"], transition["control_matrix"]
                )
            ]
        observations.append(obs)
        controls.append(actions)
    return torch.tensor(observations), torch.tensor(controls), fingerprint.hexdigest()


def fit_affine(inputs, outputs):
    inputs = inputs.flatten(0, -2).double()
    outputs = outputs.flatten(0, -2).double()
    design = torch.cat([inputs, torch.ones_like(inputs[:, :1])], -1)
    return torch.linalg.lstsq(design, outputs, driver="gelsd").solution.float()


def affine(x, weights):
    return x @ weights[:-1] + weights[-1]


class Predictor(nn.Module):
    def __init__(self, arm, seed):
        super().__init__()
        self.arm = arm
        self.encoder = nn.Sequential(nn.Linear(6, 64), nn.Tanh(), nn.Linear(64, 4))
        self.trunk = nn.Sequential(
            nn.Linear(5, 80), nn.Tanh(), nn.Linear(80, 80), nn.Tanh()
        )
        # A common initial last layer permits a dense readout or two equal-width heads.
        self.head = nn.Linear(80, 4)
        basis = torch.eye(4)
        if arm != "dense":
            rng = torch.Generator().manual_seed(seed + 1000)
            basis, _ = torch.linalg.qr(torch.randn(4, 4, generator=rng))
        if arm in ("free", "opf"):
            self.basis = nn.Parameter(basis)
        else:
            self.register_buffer("basis", basis)

    def predict(self, z, control):
        hidden = self.trunk(torch.cat([z, control], dim=-1))
        if self.arm == "dense":
            return self.head(hidden)
        return torch.cat(
            [
                nn.functional.linear(hidden, w, b)
                for w, b in zip(self.head.weight.chunk(2), self.head.bias.chunk(2))
            ],
            dim=-1,
        )


def activity(x):
    return (0.01 - (x.var(0, unbiased=False) + 1e-6).sqrt()).relu().mean()


def train(arm, seed, obs, controls, deadline):
    torch.manual_seed(seed)
    model = Predictor(arm, seed)
    target = copy.deepcopy(model.encoder).requires_grad_(False)
    optimizer = torch.optim.Adam(model.parameters(), lr=0.001)
    rng = torch.Generator().manual_seed(seed + 2000)
    current, future = obs[:, :-1].reshape(-1, 6), obs[:, 1:].reshape(-1, 6)
    actions = controls[:, :-1].reshape(-1, 1)
    for step in range(1000):
        if step % 25 == 0 and time.monotonic() >= deadline:
            raise TimeoutError("comparison CPU run exceeded its wall-time budget")
        ix = torch.randint(len(current), (64,), generator=rng)
        z = model.encoder(current[ix])
        factors = target(future[ix]) @ model.basis.T
        loss = (model.predict(z, actions[ix]) - factors).square().mean()
        loss = loss + 0.1 * (activity(z) + activity(factors))
        if arm == "opf":
            loss = (
                loss
                + 0.05 * (model.basis @ model.basis.T - torch.eye(4)).square().mean()
            )
        if not torch.isfinite(loss):
            raise ValueError("nonfinite optimization loss")
        optimizer.zero_grad()
        loss.backward()
        optimizer.step()
        with torch.no_grad():
            for frozen, online in zip(target.parameters(), model.encoder.parameters()):
                frozen.lerp_(online, 0.01)
    return model


@torch.no_grad()
def score(model, linear_weights, train_obs, obs, controls):
    if model is None:
        embed = lambda x: x
        read = lambda z: z
        advance = lambda z, u: affine(torch.cat([z, u], -1), linear_weights)
        geom = None
    else:
        basis = model.basis
        if torch.linalg.matrix_rank(basis) != 4:
            raise ValueError("rank-deficient analysis")
        inverse = torch.linalg.pinv(basis)
        embed = model.encoder
        readout = fit_affine(embed(train_obs), train_obs)
        read = lambda z: affine(z, readout)
        advance = lambda z, u: (
            model.predict(z, u) @ inverse.T
            if model.arm != "dense"
            else model.predict(z, u)
        )
        state = embed(obs)
        factors = state @ basis.T
        geom = {
            "analysis_condition": torch.linalg.cond(basis).item(),
            "factor_std": factors.flatten(0, 1).std(0, unbiased=False).tolist(),
            "synthesis_mse": ((factors @ inverse.T) - state).square().mean().item(),
        }
    metrics = {
        "readout_mse": (read(embed(obs)) - obs).square().mean().item(),
        "geometry": geom,
        "mse": {},
    }
    predictions = {}
    for horizon in HORIZONS:
        width = obs.shape[1] - horizon
        z = embed(obs[:, :width])
        for j in range(horizon):
            z = advance(z, controls[:, j : j + width])
        prediction = read(z)
        metrics["mse"][str(horizon)] = (
            (prediction - obs[:, horizon:]).square().mean().item()
        )
        predictions[str(horizon)] = prediction.numpy()
    return metrics, predictions


def decide(rows):
    by_arm = {
        arm: np.array([r["test"]["mse"]["16"] for r in rows if r["arm"] == arm])
        for arm in ARMS
    }
    comparisons = {}
    for arm in ARMS[:-1]:
        diff = by_arm["opf"] - by_arm[arm]
        mean = diff.mean().item()
        half = 2.7764451052 * diff.std(ddof=1) / math.sqrt(len(SEEDS))
        comparisons[arm] = {
            "opf_minus_comparator": mean,
            "paired_t95": [mean - half, mean + half],
            "relative_reduction": -mean / by_arm[arm].mean(),
            "opf_wins": int((diff < 0).sum()),
        }
    proceed = all(
        c["relative_reduction"] >= 0.05 and c["opf_wins"] >= 4
        for c in comparisons.values()
    )
    return {"recommendation": "proceed" if proceed else "stop", "paired": comparisons}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    started = time.monotonic()
    recipe = json.loads((HERE / "sources.json").read_text())["synthetic"]
    obs, controls, data_hash = generate(recipe)
    parts = {}
    for split in ("train", "validation", "test"):
        lo, hi = recipe["data"]["split"][split + "_ids"]
        parts[split] = slice(lo, hi + 1)
    membership = [i for ids in parts.values() for i in range(ids.start, ids.stop)]
    if membership != list(range(len(obs))):
        raise ValueError("trajectory splits overlap or omit data")
    train_ids = parts["train"]
    mean = obs[train_ids].mean((0, 1))
    std = obs[train_ids].std((0, 1), unbiased=False)
    obs = (obs - mean) / std
    train_obs, train_control = obs[train_ids], controls[train_ids]
    arrays = {
        "test_observations": obs[parts["test"]].numpy(),
        "test_controls": controls[parts["test"]].numpy(),
    }
    rows = []
    for seed in SEEDS:
        for arm in ARMS:
            now = time.monotonic()
            model, weights = None, None
            if arm == "linear":
                weights = fit_affine(
                    torch.cat([train_obs[:, :-1], train_control[:, :-1]], -1),
                    train_obs[:, 1:],
                )
                counts = {"optimized": 48, "readout": 0, "ema": 0, "rollout_macs": 42}
            else:
                model = train(arm, seed, train_obs, train_control, started + 600)
                counts = {
                    "optimized": sum(p.numel() for p in model.parameters()),
                    "readout": 30,
                    "ema": sum(p.numel() for p in model.encoder.parameters()),
                    "rollout_macs": 5 * 80
                    + 80 * 80
                    + 80 * 4
                    + (16 if arm != "dense" else 0),
                }
            row = {"seed": seed, "arm": arm, "counts": counts}
            for split in ("validation", "test"):
                ids = parts[split]
                row[split], pred = score(
                    model, weights, train_obs, obs[ids], controls[ids]
                )
                if split == "test":
                    for h, values in pred.items():
                        arrays[f"{seed}_{arm}_{h}"] = values
            row["seconds"] = time.monotonic() - now
            with (args.output / "progress.jsonl").open("a", encoding="utf-8") as log:
                log.write(json.dumps(row, allow_nan=False) + "\n")
            rows.append(row)
    result = {
        "schema": "opf-synthetic.v1",
        "command": "python evaluate.py OUTPUT",
        "device": "cpu",
        "threads": 1,
        "python": platform.python_version(),
        "platform": platform.platform(),
        "torch": str(torch.__version__),
        "numpy": np.__version__,
        "dataset_sha256": data_hash,
        "training_mean": mean.tolist(),
        "training_std": std.tolist(),
        "rows": rows,
        "decision": decide(rows),
        "inputs_sha256": {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (Path(__file__), HERE / "sources.json", HERE / "PROTOCOL.md")
        },
    }
    np.savez_compressed(args.output / "predictions.npz", **arrays)
    result["predictions_sha256"] = hashlib.sha256(
        (args.output / "predictions.npz").read_bytes()
    ).hexdigest()
    result["elapsed_seconds"] = time.monotonic() - started
    if result["elapsed_seconds"] > 600:
        raise TimeoutError("comparison exceeded the budget")
    (args.output / "results.json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )
    print(result["decision"]["recommendation"], f"{result['elapsed_seconds']:.1f} s")


if __name__ == "__main__":
    main()
