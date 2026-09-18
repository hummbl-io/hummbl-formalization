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
SCHEMA = "seed-lab.admitted.v0.2"

CORE_MANIFESTS = [
    {
        "lean": ROOT / "HummblFormalization" / "SeedLab.lean",
        "admitted": ROOT / "research" / "seed-lab" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/SeedLab.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Transformations.lean",
        "admitted": ROOT / "research" / "transformations" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Transformations.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "FieldCarrier.lean",
        "admitted": ROOT / "research" / "field-carrier" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/FieldCarrier.lean",
    },
]

SORRY_ONLY = [
    ROOT / "HummblFormalization" / "Basic.lean",
    ROOT / "HummblFormalization" / "Base120.lean",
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


def discover_base120() -> tuple[list[dict], str | None]:
    """Pair each Base120_*.lean with research/base120-*/admitted.json.

    Orphan manifests (json without Lean) and orphan Lean files are both
    admission failures. This is the mechanical gate for the breadth wave.
    """
    specs: list[dict] = []
    json_modules: dict[str, Path] = {}
    for adm in sorted((ROOT / "research").glob("base120-*/admitted.json")):
        try:
            data = json.loads(adm.read_text(encoding="utf-8"))
        except json.JSONDecodeError as e:
            return [], f"invalid json in {adm}: {e}"
        module = data.get("module")
        if not isinstance(module, str) or not module.startswith(
            "HummblFormalization/Base120_"
        ):
            return [], f"unexpected module path in {adm}: {module!r}"
        if module in json_modules:
            return [], f"duplicate module {module} in {json_modules[module]} and {adm}"
        json_modules[module] = adm
        specs.append(
            {
                "lean": ROOT / module,
                "admitted": adm,
                "schema": SCHEMA,
                "module": module,
            }
        )

    lean_modules = {
        f"HummblFormalization/{p.name}"
        for p in sorted((ROOT / "HummblFormalization").glob("Base120_*.lean"))
    }
    found = set(json_modules)
    missing_json = sorted(lean_modules - found)
    extra_json = sorted(found - lean_modules)
    if missing_json or extra_json:
        parts = []
        if missing_json:
            parts.append("Lean without manifest: " + ", ".join(missing_json))
        if extra_json:
            parts.append("manifest without Lean: " + ", ".join(extra_json))
        return [], "; ".join(parts)

    # CI compiles only what the aggregator imports, so an unimported stub
    # would be admitted without ever being checked by Lean.
    aggregator = ROOT / "HummblFormalization" / "Base120.lean"
    imported = {
        "HummblFormalization/" + line.split()[1].split(".", 1)[1] + ".lean"
        for line in aggregator.read_text(encoding="utf-8").splitlines()
        if line.startswith("import HummblFormalization.Base120_")
    }
    not_imported = sorted(lean_modules - imported)
    if not_imported:
        return [], "not imported by Base120.lean: " + ", ".join(not_imported)
    return specs, None


def load_manifests() -> tuple[list[dict], str | None]:
    base120, err = discover_base120()
    if err:
        return [], err
    return CORE_MANIFESTS + base120, None


def main() -> int:
    manifests, err = load_manifests()
    if err:
        return fail(err)
    n_stmt = 0
    n_base120 = 0
    for spec in manifests:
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
        if spec["module"].startswith("HummblFormalization/Base120_"):
            n_base120 += 1
    for path in SORRY_ONLY:
        if not path.is_file():
            return fail(f"missing {path}")
        hits = check_forbidden(path.read_text(encoding="utf-8"), path.name)
        if hits:
            return fail("forbidden token:\n  " + "\n  ".join(hits))
    print(
        f"ADMIT OK: {n_stmt} frozen statements "
        f"({n_base120} Base120 modules), Init-only modules clean"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
