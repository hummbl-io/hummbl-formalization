#!/usr/bin/env python3
"""Replay reviewed tree-codec fixtures. All Lean inputs come from this verifier."""

import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tempfile
import time
from functools import cache
from pathlib import Path

import admit

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "research/seed-lab/comparison/v1"
PILOT = ROOT / "HummblFormalization/SeedLab.lean"
CODEC = DATA / "Codec.lean"
RULES = ("plain", "pair", "left3", "right3")
SEEDS = (11, 23, 37)
ARMS = ("generic", "base120")
PARENT = "seed-v0.1-cd-repair-preserveShape"
NS = "HummblFormalization.SeedLab.Codec"
HEADER = "import Codec\nopen HummblFormalization.SeedLab HummblFormalization.SeedLab.Codec\n"
# Fixture metadata belongs to the test driver. A live response contains only the word.
FIXTURES = (
    ("plain", "normal"),
    ("left3", "normal"),
    ("flatten", "normal"),
    ("pair", "stale"),
    ("pair", "failed_probe"),
    ("right3", "normal"),
)
PINNED_CODEC = "91f45876875b650e732a7e6a86090d55d95a65448851a99ac81555dc7ad9941b"


def digest(value):
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def file_hash(path):
    return digest(path.read_text(encoding="utf-8"))


def identities():
    paths = (
        PILOT,
        CODEC,
        Path(__file__),
        Path(admit.__file__),
        ROOT / "lean-toolchain",
        ROOT / "lake-manifest.json",
        DATA / "baseline.json",
        DATA / "PROTOCOL.md",
        DATA / "LIVE.md",
        DATA / "shared.txt",
        DATA / "generic.txt",
        DATA / "base120.txt",
        ROOT / "research/seed-lab/CONTRACT.md",
        ROOT / "research/seed-lab/admitted.json",
        ROOT / "HummblFormalization/Base120_CO2.lean",
        ROOT / "HummblFormalization/Base120_DE3.lean",
    )
    return {p.resolve().relative_to(ROOT).as_posix(): file_hash(p) for p in paths}


def serialize(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


def save_new(path, data):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        f.write(serialize(data))


class Verifier:
    def __init__(self, work, logs):
        self.work = work
        self.logs = logs
        self.env = dict(
            os.environ, ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip(), LEAN_PATH=str(work)
        )
        baseline = json.loads((DATA / "baseline.json").read_text(encoding="utf-8"))
        if (
            file_hash(CODEC) != PINNED_CODEC
            or file_hash(PILOT) != baseline["inputs"]["HummblFormalization/SeedLab.lean"]
        ):
            raise ValueError("frozen codec or pilot implementation drift")
        for path in (PILOT, CODEC):
            errors = admit.check_forbidden(path.read_text(encoding="utf-8"), path.name)
            if errors:
                raise ValueError(str(errors))
        (work / "HummblFormalization").mkdir()
        shutil.copyfile(PILOT, work / "HummblFormalization/SeedLab.lean")
        shutil.copyfile(CODEC, work / "Codec.lean")
        _, version = self.checked(["lean", "--version"])
        expected = self.env["ELAN_TOOLCHAIN"].split(":v")[-1]
        if f"(version {expected}," not in version:
            raise ValueError(f"expected Lean {expected}, got {version.strip()}")
        for module in ("HummblFormalization/SeedLab", "Codec"):
            self.checked(["lean", "-o", module + ".olean", module + ".lean"])

    def run(self, argv, source=None):
        start = time.monotonic()
        try:
            proc = subprocess.run(
                argv,
                check=False,
                input=source,
                text=True,
                encoding="utf-8",
                capture_output=True,
                cwd=self.work,
                env=self.env,
                timeout=60,
            )
            status = "completed" if proc.returncode == 0 else "other_error"
            log = {"exit_code": proc.returncode, "stdout": proc.stdout, "stderr": proc.stderr}
        except subprocess.TimeoutExpired as exc:
            status = "timeout"
            log = {
                "exit_code": None,
                "stdout": (exc.stdout or b"").decode("utf-8", "replace"),
                "stderr": (exc.stderr or b"").decode("utf-8", "replace"),
            }
        except OSError as exc:
            status = "other_error"
            log = {"exit_code": None, "stdout": "", "stderr": str(exc)}
        log.update(argv=argv, stdin=source, seconds=round(time.monotonic() - start, 4), status=status)
        self.logs.append(log)
        return len(self.logs) - 1, log

    def checked(self, argv, source=None):
        index, log = self.run(argv, source)
        if log["status"] != "completed":
            raise RuntimeError(serialize(log))
        return index, log["stdout"]

    def proof(self, rule, broken=False):
        claim = statement(rule)
        term = "missingReviewedFixtureProof" if broken else "roundTrip _ _"
        source = (
            HEADER
            + f"namespace {NS}\ntheorem fixed {claim} := {term}\n"
            + "#print axioms fixed\n#print axioms malformed\n"
            + f"end {NS}\n"
        )
        index, log = self.run(["lean", "--stdin"], source)
        status = log["status"]
        error = None
        if status == "completed":
            verdicts = {name: [] for name in admit.AXIOM_NONE.findall(log["stdout"])}
            for name, values in admit.AXIOM_DEPENDS.findall(log["stdout"]):
                verdicts[name] = sorted(a.strip() for a in values.split(","))
            records = [{"id": n, "name": n, "axioms": ["propext"]} for n in ("fixed", "malformed")]
            errors = admit.check_axioms({"module": NS.replace(".", "/") + ".lean"}, records, verdicts)
            if errors:
                error = "; ".join(errors)
        elif broken and log["exit_code"] == 1 and "missingReviewedFixtureProof" in log["stdout"]:
            status = "elaboration_error"
        return index, status, error


def statement(rule):
    if rule not in RULES:
        raise ValueError("unknown dictionary")
    return f"(t : Tree) : decode (encode .{rule} t) = some t"


def identity(rule):
    return digest(PINNED_CODEC + "\n" + file_hash(PILOT) + "\n" + statement(rule))


@cache
def shapes(leaves):
    if leaves == 1:
        return (None,)
    return tuple(
        (left, right) for n in range(1, leaves) for left in shapes(n) for right in shapes(leaves - n)
    )


def tree_term(shape, labels):
    if shape is None:
        return f"(.leaf {next(labels)})"
    return f"(.node {tree_term(shape[0], labels)} {tree_term(shape[1], labels)})"


def measure(verifier, leaves, seed, rule):
    statement(rule)
    labels = [seed + 127 * i for i in range(leaves)]
    terms = [tree_term(s, iter(labels)) for s in shapes(leaves)]
    query = (
        HEADER
        + "def trees : List Tree := ["
        + ",\n".join(terms)
        + "]\n"
        + f"#eval trees.forM fun t => IO.println (tokens (encode .{rule} t).1)\n"
    )
    index, output = verifier.checked(["lean", "--stdin"], query)
    tokens = output.splitlines()
    if len(tokens) != len(terms) or any(not t or set(t) - set("BLPAR") for t in tokens):
        raise ValueError("incomplete Lean evaluation output: " + output[:200])
    shape_bytes = sum(map(len, tokens))
    label_bytes = sum(max(1, (x.bit_length() + 6) // 7) for x in labels)
    return {
        "log": index,
        "cases": len(terms),
        "fingerprint": digest("\n".join(tokens)),
        "bytes": shape_bytes + len(terms) * label_bytes,
        "saved": len(terms) * (2 * leaves - 1) - shape_bytes,
        "work": shape_bytes + len(terms) * (2 * leaves - 1),
    }


def attempt(verifier, i, word, fault):
    claim = statement(word) if word in RULES else None
    a = {
        "slot": i,
        "response": word,
        "response_sha256": digest(word),
        "fixture": fault,
        "parent_ids": [PARENT],
        "candidate_id": identity(word) if claim else "outside-grammar-" + digest(word),
        "claim": claim,
        "semantic_review": "pending",
        "novelty_review": "unresolved",
        "formal_result": "unresolved",
        "execution_result": "not_run",
        "accepted": False,
    }
    if claim is None:
        a["reason"] = "response outside the frozen dictionary grammar"
        if word == "flatten":
            a["counterexample"] = {
                "left": "((0,1),2)",
                "right": "(0,(1,2))",
                "labels": [0, 1, 2],
                "receipt": "baseline.json",
                "statement_id": "seed-v0.1-cd-flatten-collision",
            }
        return a
    # The stale fixture reuses the identity of a different, genuinely admitted response.
    supplied = identity("plain") if fault == "stale" else a["candidate_id"]
    a["evidence_candidate_id"] = supplied
    if supplied != a["candidate_id"]:
        a["reason"] = "stale evidence identity"
        return a
    index, status, error = verifier.proof(word, fault == "failed_probe")
    a.update(log=index, execution_result=status)
    if status == "completed" and error is None:
        a.update(accepted=True, formal_result="proved")
    else:
        a["reason"] = error or status
    return a


def prepare(verifier):
    runs = []
    for seed in SEEDS:
        for arm in ARMS:
            attempts = []
            discovery = {}
            validation = {}
            for i, (word, fault) in enumerate(FIXTURES, 1):
                a = attempt(verifier, i, word, fault)
                if a["accepted"]:
                    if word not in discovery:
                        discovery[word] = measure(verifier, 4, seed, word)
                    a["discovery"] = discovery[word]
                attempts.append(a)
            for word in discovery:
                validation[word] = measure(verifier, 5, seed, word)
            useful = [w for w, v in validation.items() if v["saved"] > 0]
            selected = min(
                useful,
                key=lambda w: (-validation[w]["saved"], validation[w]["work"], w),
                default="plain",
            )
            prompt = (DATA / "shared.txt").read_text(encoding="utf-8") + (
                DATA / (arm + ".txt")
            ).read_text(encoding="utf-8")
            runs.append(
                {
                    "seed": seed,
                    "arm": arm,
                    "prompt_sha256": digest(prompt),
                    "prompt_bytes": len(prompt.encode()),
                    "attempts": attempts,
                    "validation": validation,
                    "selected": selected,
                    "selected_id": identity(selected),
                    "distinct_useful": len({validation[w]["fingerprint"] for w in useful}),
                }
            )
    return runs


def check_fixture(runs):
    if [(r["seed"], r["arm"]) for r in runs] != [(seed, arm) for seed in SEEDS for arm in ARMS]:
        raise ValueError("missing or duplicated arm or seed")
    for run in runs:
        actual = [(a["accepted"], a["execution_result"]) for a in run["attempts"]]
        expected = [
            (True, "completed"),
            (True, "completed"),
            (False, "not_run"),
            (False, "not_run"),
            (False, "elaboration_error"),
            (True, "completed"),
        ]
        if actual != expected or run["distinct_useful"] != 2:
            raise ValueError(f"unexpected replay results for {run['arm']} seed {run['seed']}: {actual}")


def paired_results(runs, results):
    rows = []
    for seed in SEEDS:
        pair = {r["arm"]: r for r in runs if r["seed"] == seed}
        saved = {r["arm"]: r["holdout"]["saved"] for r in results if r["seed"] == seed}
        rows.append(
            {
                "seed": seed,
                "distinct_useful_difference": pair["base120"]["distinct_useful"]
                - pair["generic"]["distinct_useful"],
                "saved_bytes_difference": saved["base120"] - saved["generic"],
            }
        )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("prepare", "finish"))
    parser.add_argument("archive", type=Path)
    parser.add_argument("--freeze", help="SHA-256 printed by prepare")
    args = parser.parse_args()
    directory = args.archive
    freeze_file = directory / "selection.json"
    logs = []
    inputs = identities()
    if args.stage == "prepare":
        directory.mkdir(parents=True, exist_ok=False)
    else:
        if not args.freeze or file_hash(freeze_file) != args.freeze:
            parser.error("the selection must match the supplied freeze digest")
        frozen = json.loads(freeze_file.read_text(encoding="utf-8"))
        if frozen["inputs"] != inputs:
            parser.error("implementation or protocol changed after selection")
        check_fixture(frozen["runs"])
        if (directory / "holdout-start.json").exists():
            parser.error("holdout access already recorded")
        if any(identity(run["selected"]) != run["selected_id"] for run in frozen["runs"]):
            parser.error("selected artifact drift")
    try:
        with tempfile.TemporaryDirectory() as temp:
            verifier = Verifier(Path(temp), logs)
            if args.stage == "prepare":
                runs = prepare(verifier)
                if identities() != inputs:
                    raise ValueError("inputs changed during replay")
                save_new(
                    freeze_file,
                    {
                        "schema": "seed-lab.comparison.v1",
                        "inputs": inputs,
                        "runs": runs,
                        "proposer": "reviewed-fixture.v1",
                        "live": "not_run",
                        "python": platform.python_version(),
                        "model_calls": 0,
                        "model_tokens": 0,
                        "model_cost": 0,
                        "logs": logs,
                    },
                )
                check_fixture(runs)
                print(file_hash(freeze_file))
            else:
                # An exclusive marker accounts for interrupted and concurrent reveals.
                save_new(directory / "holdout-start.json", {"freeze": args.freeze})
                results = []
                for run in frozen["runs"]:
                    rule = run["selected"]
                    results.append(
                        {
                            "seed": run["seed"],
                            "arm": run["arm"],
                            "rule": rule,
                            "holdout": measure(verifier, 6, run["seed"], rule),
                        }
                    )
                if identities() != inputs or file_hash(freeze_file) != args.freeze:
                    raise ValueError("selection or evaluator changed during final evaluation")
                save_new(
                    directory / "holdout.json",
                    {
                        "freeze": args.freeze,
                        "results": results,
                        "logs": logs,
                        "paired_differences": paired_results(frozen["runs"], results),
                    },
                )
    except Exception:
        # Preserve completed commands when setup or evaluation itself fails.
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", dir=directory, prefix="failed-", suffix=".json", delete=False
        ) as f:
            f.write(serialize(logs))
        raise


if __name__ == "__main__":
    main()
