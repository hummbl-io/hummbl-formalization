"""Audit the published predictions and recompute the preregistered primary decision."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
UPSTREAM_STREAM = "809212a37d7cd2e367111048019773e24f2fa03f0cf46d4538a440567b2fd249"


def verify(directory):
    results = json.loads((directory / "results.json").read_text(encoding="utf-8"))
    if results["dataset_sha256"] != UPSTREAM_STREAM:
        raise ValueError("generated dataset differs from the pinned upstream audit")
    for name in ("evaluate.py", "sources.json", "PROTOCOL.md"):
        if (
            hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            != results["inputs_sha256"][name]
        ):
            raise ValueError(f"input changed: {name}")
    archive = directory / "predictions.npz"
    if (
        hashlib.sha256(archive.read_bytes()).hexdigest()
        != results["predictions_sha256"]
    ):
        raise ValueError("prediction archive changed")
    seeds = (11, 23, 37, 53, 71)
    arms = ("linear", "dense", "free", "fixed", "opf")
    scores = {}
    with np.load(archive, allow_pickle=False) as data:
        observations = data["test_observations"]
        if observations.shape != (4, 96, 6) or data["test_controls"].shape != (
            4,
            96,
            1,
        ):
            raise ValueError("unexpected test split dimensions")
        for row in results["rows"]:
            key = (row["seed"], row["arm"])
            if key in scores:
                raise ValueError(f"duplicate result {key}")
            for h in (1, 4, 16):
                pred = data[f"{key[0]}_{key[1]}_{h}"]
                target = observations[:, h:]
                if pred.shape != target.shape or not np.isfinite(pred).all():
                    raise ValueError("invalid forecast")
                mse = np.mean((pred.astype("float64") - target) ** 2)
                np.testing.assert_allclose(
                    mse, row["test"]["mse"][str(h)], rtol=3e-6, atol=0
                )
            scores[key] = mse
    if set(scores) != {(s, a) for s in seeds for a in arms}:
        raise ValueError("incomplete experiment")
    opf = np.array([scores[s, "opf"] for s in seeds])
    proceed = True
    for arm in arms[:-1]:
        baseline = np.array([scores[s, arm] for s in seeds])
        differences = opf - baseline
        lower = 1 - opf.mean() / baseline.mean()
        wins = int((differences < 0).sum())
        summary = results["decision"]["paired"][arm]
        half = 2.7764451052 * differences.std(ddof=1) / np.sqrt(5)
        np.testing.assert_allclose(
            [differences.mean() - half, differences.mean() + half],
            summary["paired_t95"],
            rtol=2e-5,
        )
        np.testing.assert_allclose(lower, summary["relative_reduction"], rtol=2e-5)
        if wins != summary["opf_wins"]:
            raise ValueError("win count mismatch")
        proceed &= lower >= 0.05 and wins >= 4
    if results["decision"]["recommendation"] != ("proceed" if proceed else "stop"):
        raise ValueError("decision mismatch")
    print(
        "Verified upstream stream, input hashes, 75 test forecasts and all four paired comparisons."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    verify(parser.parse_args().directory)
