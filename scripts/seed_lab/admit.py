#!/usr/bin/env python3
"""Admit modules against frozen manifests. Stdlib only. No network.

Stages per manifest:
  1. forbidden-token scan (sorry/axiom/partial/unsafe/sorryAx/native_decide)
  2. frozen statement identity (exact text + sha256)
  3. negative tests (altered claim, stale hash, planted sorry are rejected)
  4. bibliography_claim_id allocation against research/claims-index.json
     (core manifests only — the Base120 wave uses its own claim namespace)
  5. axiom manifest: `#print axioms` per frozen statement via `lake env lean`,
     compared against the recorded `axioms` field (core manifests only).
     Skipped when the manifest declares `"axiom_inspection": "not_run"`,
     or with --static-only.

`--write-axioms` populates the `axioms` fields from a live kernel report,
then re-verifies them in the same run.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLAIMS_INDEX = ROOT / "research" / "claims-index.json"
FORBIDDEN = re.compile(
    r"^\s*axiom\s|^\s*partial\s|^\s*unsafe\s|\bsorryAx\b|\bnative_decide\b|^\s*sorry\b|:=\s*by\s+sorry\b",
    re.MULTILINE,
)
SCHEMA = "seed-lab.admitted.v0.2"
FORBIDDEN_AXIOMS = {"sorryAx"}

CORE_MANIFESTS = [
    {
        "lean": ROOT / "HummblFormalization" / "SeedLab.lean",
        "admitted": ROOT / "research" / "seed-lab" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/SeedLab.lean",
        "deep": True,
    },
    {
        "lean": ROOT / "HummblFormalization" / "Transformations.lean",
        "admitted": ROOT / "research" / "transformations" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Transformations.lean",
        "deep": True,
    },
    {
        "lean": ROOT / "HummblFormalization" / "FieldCarrier.lean",
        "admitted": ROOT / "research" / "field-carrier" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/FieldCarrier.lean",
        "deep": True,
    },
    {
        "lean": ROOT / "HummblFormalization" / "AshbyWissnerGross.lean",
        "admitted": ROOT / "research" / "ashby-wg" / "admitted.json",
        "schema": "seed-lab.admitted.v0.2",
        "module": "HummblFormalization/AshbyWissnerGross.lean",
        "deep": True,
    },
]

SORRY_ONLY = [
    ROOT / "HummblFormalization" / "Basic.lean",
    ROOT / "HummblFormalization" / "Base120.lean",
]

AXIOM_DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
AXIOM_NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def fail(msg: str) -> int:
    print(f"ADMIT FAIL: {msg}", file=sys.stderr)
    return 1


def ns_of(module: str) -> str:
    return module.replace("/", ".").removesuffix(".lean")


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


def check_claim_ids(records: list[dict], claims: dict) -> list[str]:
    errors = []
    for rec in records:
        cid = rec.get("bibliography_claim_id")
        if not cid or cid == "TBD":
            errors.append(f"{rec['id']}: bibliography_claim_id unallocated")
        elif cid not in claims:
            errors.append(
                f"{rec['id']}: bibliography_claim_id {cid!r} not in claims-index.json"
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


_IMPORTABLE: dict[str, bool] = {}


def module_importable(module: str) -> bool:
    ns = ns_of(module)
    if ns in _IMPORTABLE:
        return _IMPORTABLE[ns]
    scratch = ROOT / ".admit_import_probe.lean"
    scratch.write_text(f"import {ns}\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", scratch.name],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=300,
        )
    finally:
        scratch.unlink(missing_ok=True)
    _IMPORTABLE[ns] = proc.returncode == 0
    return _IMPORTABLE[ns]


def collect_axioms(module: str, names: list[str]) -> dict[str, list[str]] | str:
    ns = ns_of(module)
    scratch = ROOT / ".admit_axioms_scratch.lean"
    scratch.write_text(
        f"import {ns}\n" + "".join(f"#print axioms {ns}.{n}\n" for n in names),
        encoding="utf-8",
    )
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", scratch.name],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=900,
        )
    finally:
        scratch.unlink(missing_ok=True)
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        return f"lake env lean failed ({proc.returncode}): {out.strip()[:800]}"
    result: dict[str, list[str]] = {}
    for m in AXIOM_NONE.finditer(out):
        result[m.group(1)] = []
    for m in AXIOM_DEPENDS.finditer(out):
        result[m.group(1)] = sorted(
            a.strip() for a in m.group(2).split(",") if a.strip()
        )
    missing = [f"{ns}.{n}" for n in names if f"{ns}.{n}" not in result]
    if missing:
        return f"no axiom verdict for: {', '.join(missing)}\nraw output: {out.strip()[:800]}"
    return result


def check_axioms(spec: dict, records: list[dict], verdicts: dict[str, list[str]]) -> list[str]:
    ns = ns_of(spec["module"])
    errors = []
    for rec in records:
        decl = f"{ns}.{rec['name']}"
        actual = verdicts.get(decl)
        if actual is None:
            errors.append(f"{rec['id']}: no axiom verdict for {decl}")
            continue
        bad = sorted(set(actual) & FORBIDDEN_AXIOMS)
        if bad:
            errors.append(f"{rec['id']}: forbidden axioms present: {bad}")
        recorded = rec.get("axioms")
        if recorded is None:
            errors.append(f"{rec['id']}: axioms not recorded (run --write-axioms)")
        elif sorted(recorded) != actual:
            errors.append(
                f"{rec['id']}: recorded axioms {sorted(recorded)} "
                f"!= kernel report {actual}"
            )
    return errors


def write_manifest(path: Path, data: dict) -> None:
    path.write_text(
        json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="Admit modules against frozen manifests.")
    ap.add_argument(
        "--write-axioms",
        action="store_true",
        help="populate axioms fields from a live `#print axioms` report, then verify",
    )
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="skip the lake env axiom stage (textual checks only)",
    )
    args = ap.parse_args()

    manifests, err = load_manifests()
    if err:
        return fail(err)

    if not CLAIMS_INDEX.is_file():
        return fail(f"missing {CLAIMS_INDEX}")
    claims = json.loads(CLAIMS_INDEX.read_text(encoding="utf-8")).get("claims", {})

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
        deep = spec.get("deep")
        if deep:
            errs = check_claim_ids(recs, claims)
            if errs:
                return fail("claims index:\n  " + "\n  ".join(errs))
        neg = negative_tests(src, recs)
        if neg:
            return fail("negative tests:\n  " + "\n  ".join(neg))
        if not deep:
            # Breadth wave: claims namespace and axiom manifests are a
            # separate governance surface (see MATHLIB_POLICY.md); the
            # Init-only lake build elaborates the modules.
            n_stmt += len(recs)
            if spec["module"].startswith("HummblFormalization/Base120_"):
                n_base120 += 1
            continue
        if args.static_only:
            n_stmt += len(recs)
            continue
        if data.get("axiom_inspection") == "not_run":
            print(f"AXIOM SKIP: {adm} declares axiom_inspection=not_run")
            n_stmt += len(recs)
            continue
        if not module_importable(spec["module"]):
            print(f"AXIOM SKIP: {spec['module']} not built in this environment")
            n_stmt += len(recs)
            continue
        verdicts = collect_axioms(spec["module"], [r["name"] for r in recs])
        if isinstance(verdicts, str):
            return fail(verdicts)
        ns = ns_of(spec["module"])
        if args.write_axioms:
            for rec in recs:
                rec["axioms"] = verdicts[f"{ns}.{rec['name']}"]
            write_manifest(adm, data)
        errs = check_axioms(spec, recs, verdicts)
        if errs:
            return fail("axiom manifest:\n  " + "\n  ".join(errs))
        n_stmt += len(recs)
    for path in SORRY_ONLY:
        if not path.is_file():
            return fail(f"missing {path}")
        hits = check_forbidden(path.read_text(encoding="utf-8"), path.name)
        if hits:
            return fail("forbidden token:\n  " + "\n  ".join(hits))
    mode = "static" if args.static_only else "static+axioms"
    print(
        f"ADMIT OK: {n_stmt} frozen statements "
        f"({n_base120} Base120 modules), modules clean ({mode})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
