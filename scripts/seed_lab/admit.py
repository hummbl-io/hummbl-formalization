#!/usr/bin/env python3
"""Admit Seed Lab v0.1 core. Stdlib only. No network."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "HummblFormalization" / "SeedLab.lean"
ADMITTED = ROOT / "research" / "seed-lab" / "admitted.json"
FORBIDDEN = re.compile(
    r"^\s*axiom\s|^\s*partial\s|^\s*unsafe\s|\bsorryAx\b|\bnative_decide\b|^\s*sorry\b|:=\s*by\s+sorry\b",
    re.MULTILINE,
)


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def fail(msg: str) -> int:
    print(f"ADMIT FAIL: {msg}", file=sys.stderr)
    return 1


def load_admitted() -> dict:
    return json.loads(ADMITTED.read_text(encoding="utf-8"))


def strip_comments(src: str) -> str:
    """Drop Lean line comments and nested `/- ... -/` blocks."""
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


def check_forbidden(src: str) -> list[str]:
    hits = []
    code = strip_comments(src)
    for i, line in enumerate(code.splitlines(), 1):
        if FORBIDDEN.search(line):
            hits.append(f"{LEAN.name} code-line {i}: {line.strip()}")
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
    """Admission must reject altered claims, sorry, and stale hashes."""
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
    if not check_forbidden(poisoned):
        errors.append("sorry was not rejected")
    return errors


def main() -> int:
    if not LEAN.is_file():
        return fail(f"missing {LEAN}")
    if not ADMITTED.is_file():
        return fail(f"missing {ADMITTED}")
    src = LEAN.read_text(encoding="utf-8")
    data = load_admitted()
    if data.get("schema") != "seed-lab.admitted.v0.1":
        return fail("unexpected admitted schema")
    if data.get("module") != "HummblFormalization/SeedLab.lean":
        return fail("admitted module path mismatch")
    hits = check_forbidden(src)
    if hits:
        return fail("forbidden token:\n  " + "\n  ".join(hits))
    recs = data.get("statements") or []
    if not recs:
        return fail("no frozen statements")
    errs = check_statements(src, recs)
    if errs:
        return fail("\n  ".join(errs))
    neg = negative_tests(src, recs)
    if neg:
        return fail("negative tests:\n  " + "\n  ".join(neg))
    print(f"ADMIT OK: {len(recs)} frozen statements, no forbidden tokens")
    return 0


if __name__ == "__main__":
    sys.exit(main())
