#!/usr/bin/env python3
"""Admit Init-only modules. Stdlib only. No network."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FORBIDDEN = re.compile(
    r"^\s*axiom\s|^\s*partial\s|^\s*unsafe\s|\bsorryAx\b|\bnative_decide\b|^\s*sorry\b|:=\s*by\s+sorry\b",
    re.MULTILINE,
)

MANIFESTS = [
    {
        "lean": ROOT / "HummblFormalization" / "SeedLab.lean",
        "admitted": ROOT / "research" / "seed-lab" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/SeedLab.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Transformations.lean",
        "admitted": ROOT / "research" / "transformations" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Transformations.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "FieldCarrier.lean",
        "admitted": ROOT / "research" / "field-carrier" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/FieldCarrier.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN1.lean",
        "admitted": ROOT / "research" / "base120-in1" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN1.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN2.lean",
        "admitted": ROOT / "research" / "base120-in2" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN2.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN3.lean",
        "admitted": ROOT / "research" / "base120-in3" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN3.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN4.lean",
        "admitted": ROOT / "research" / "base120-in4" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN4.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN5.lean",
        "admitted": ROOT / "research" / "base120-in5" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN5.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN6.lean",
        "admitted": ROOT / "research" / "base120-in6" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN6.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN7.lean",
        "admitted": ROOT / "research" / "base120-in7" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN7.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN8.lean",
        "admitted": ROOT / "research" / "base120-in8" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN8.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN9.lean",
        "admitted": ROOT / "research" / "base120-in9" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN9.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN10.lean",
        "admitted": ROOT / "research" / "base120-in10" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN10.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN11.lean",
        "admitted": ROOT / "research" / "base120-in11" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN11.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN12.lean",
        "admitted": ROOT / "research" / "base120-in12" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN12.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN13.lean",
        "admitted": ROOT / "research" / "base120-in13" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN13.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN14.lean",
        "admitted": ROOT / "research" / "base120-in14" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN14.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN15.lean",
        "admitted": ROOT / "research" / "base120-in15" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN15.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN16.lean",
        "admitted": ROOT / "research" / "base120-in16" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN16.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN17.lean",
        "admitted": ROOT / "research" / "base120-in17" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN17.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN18.lean",
        "admitted": ROOT / "research" / "base120-in18" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN18.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN19.lean",
        "admitted": ROOT / "research" / "base120-in19" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN19.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120_IN20.lean",
        "admitted": ROOT / "research" / "base120-in20" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/Base120_IN20.lean",
    },
]

SORRY_ONLY = [
    ROOT / "HummblFormalization" / "Basic.lean",
]


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def fail(msg: str) -> int:
    print(f"ADMIT FAIL: {msg}", file=sys.stderr)
    return 1


def strip_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            nl = src.find("\n", i)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def check_forbidden(src: str, name: str) -> list[str]:
    hits = []
    code = strip_comments(src)
    for i, line in enumerate(code.splitlines(), 1):
        if FORBIDDEN.search(line):
            hits.append(f"{name} code-line {i}: {line.strip()}")
    return hits


def check_statements(src: str, records: list[dict]) -> list[str]:
    errors = []
    for rec in records:
        text = rec["text"]
        if text not in src:
            errors.append(f"missing statement {rec['id']}: {text!r}")
            continue
        digest = sha256_text(text)
        if digest != rec["sha256"]:
            errors.append(
                f"hash mismatch {rec['id']}: got {digest}, frozen {rec['sha256']}"
            )
    return errors


def negative_tests(src: str, records: list[dict]) -> list[str]:
    errors = []
    bogus = dict(records[0])
    bogus["text"] = "theorem altered_claim : False := by sorry"
    bogus["sha256"] = sha256_text(bogus["text"])
    if not check_statements(src, [bogus]):
        errors.append("altered claim was not rejected")
    stale = dict(records[0])
    stale["sha256"] = "0" * 64
    if not check_statements(src, [stale]):
        errors.append("stale hash was not rejected")
    poisoned = src + "\ntheorem planted_sorry : True := by sorry\n"
    if not check_forbidden(poisoned, "poison"):
        errors.append("sorry was not rejected")
    return errors


def main() -> int:
    n_stmt = 0
    for spec in MANIFESTS:
        lean, adm = spec["lean"], spec["admitted"]
        if not lean.is_file():
            return fail(f"missing {lean}")
        if not adm.is_file():
            return fail(f"missing {adm}")
        src = lean.read_text(encoding="utf-8")
        data = json.loads(adm.read_text(encoding="utf-8"))
        if data.get("schema") != spec["schema"]:
            return fail(f"unexpected schema in {adm}")
        if data.get("module") != spec["module"]:
            return fail(f"module path mismatch in {adm}")
        hits = check_forbidden(src, lean.name)
        if hits:
            return fail("forbidden token:\n  " + "\n  ".join(hits))
        recs = data.get("statements") or []
        if not recs:
            return fail(f"no frozen statements in {adm}")
        errs = check_statements(src, recs)
        if errs:
            return fail("\n  ".join(errs))
        neg = negative_tests(src, recs)
        if neg:
            return fail("negative tests:\n  " + "\n  ".join(neg))
        n_stmt += len(recs)
    for path in SORRY_ONLY:
        if not path.is_file():
            return fail(f"missing {path}")
        hits = check_forbidden(path.read_text(encoding="utf-8"), path.name)
        if hits:
            return fail("forbidden token:\n  " + "\n  ".join(hits))
    print(f"ADMIT OK: {n_stmt} frozen statements, Init-only modules clean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
