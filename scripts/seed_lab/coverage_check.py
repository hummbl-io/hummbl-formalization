#!/usr/bin/env python3
"""Repo-wide admission coverage for HummblFormalization. Stdlib only. No network.

Every .lean file under HummblFormalization/ must be either:

  ADMITTED      bound to a research/*/admitted.json manifest through
                scripts/seed_lab/admit.py's manifest map, or
  ACKNOWLEDGED  listed in research/admission-exemptions.json with a reason,
                an owner, and a tracking reference.

Independently of that split, every file is scanned for forbidden tokens
(sorry/axiom/partial/unsafe/sorryAx/native_decide) using admit.py's own
comment stripper and pattern, so a file outside a manifest can no longer
carry a silent `sorry`.

A stale exemption (module no longer on disk) is an error, so the exemption
list cannot quietly outlive its files.

Usage:
  python scripts/seed_lab/coverage_check.py
"""
from __future__ import annotations

import json
import shutil
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import admit  # noqa: E402

LIB = "HummblFormalization"
SCHEMA = "hummbl.admission-exemptions.v1"
EXEMPTIONS = Path("research") / "admission-exemptions.json"


def fail(msg: str) -> int:
    print(f"COVERAGE FAIL: {msg}", file=sys.stderr)
    return 1


def rel(path: Path, root: Path) -> str:
    return path.relative_to(root).as_posix()


def all_lean(root: Path) -> list[str]:
    lib = root / LIB
    if not lib.is_dir():
        return []
    return sorted(rel(p, root) for p in lib.rglob("*.lean") if p.is_file())


def manifest_modules() -> set[str]:
    """Modules bound to an admitted.json manifest, from admit.py's own map."""
    modules = {rel(m["lean"], admit.ROOT) for m in admit.CORE_MANIFESTS}
    specs, err = admit.discover_base120()
    if err:
        raise RuntimeError(f"base120 discovery failed: {err}")
    modules.update(rel(s["lean"], admit.ROOT) for s in specs)
    return modules


def load_exemptions(root: Path) -> tuple[dict[str, dict], list[str]]:
    path = root / EXEMPTIONS
    errors: list[str] = []
    if not path.is_file():
        return {}, [f"missing {EXEMPTIONS.as_posix()}"]
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        return {}, [f"invalid json in {EXEMPTIONS.as_posix()}: {e}"]
    if data.get("schema") != SCHEMA:
        return {}, [f"unexpected schema in {EXEMPTIONS.as_posix()}: {data.get('schema')!r}"]

    entries: dict[str, dict] = {}
    for i, entry in enumerate(data.get("exemptions", [])):
        if not isinstance(entry, dict):
            errors.append(f"exemption[{i}] is not an object")
            continue
        module = entry.get("module")
        if not isinstance(module, str) or not module.startswith(f"{LIB}/") or not module.endswith(".lean"):
            errors.append(f"exemption[{i}] has invalid module: {module!r}")
            continue
        if module in entries:
            errors.append(f"duplicate exemption for {module}")
            continue
        for field in ("reason", "owner", "tracking"):
            value = entry.get(field)
            if not isinstance(value, str) or not value.strip():
                errors.append(f"exemption {module}: missing {field}")
        entries[module] = entry
    return entries, errors


def check(root: Path = ROOT, admitted: set[str] | None = None) -> list[str]:
    if admitted is None:
        admitted = manifest_modules()
    files = all_lean(root)
    if not files:
        return [f"no .lean files found under {LIB}/"]

    exemptions, errors = load_exemptions(root)

    for module in files:
        src = (root / module).read_text(encoding="utf-8")
        errors.extend(admit.check_forbidden(src, module))

    unacknowledged = [m for m in files if m not in admitted and m not in exemptions]
    if unacknowledged:
        errors.append(
            "not admitted and not acknowledged: "
            + ", ".join(unacknowledged)
        )

    stale = sorted(set(exemptions) - set(files))
    if stale:
        errors.append("stale exemptions (module not on disk): " + ", ".join(stale))

    return errors


def summarize(root: Path = ROOT, admitted: set[str] | None = None) -> str:
    if admitted is None:
        admitted = manifest_modules()
    files = all_lean(root)
    exemptions, _ = load_exemptions(root)
    n_admitted = sum(1 for m in files if m in admitted)
    n_exempt = sum(1 for m in files if m not in admitted and m in exemptions)
    return (
        f"{len(files)} .lean files: {n_admitted} admitted, "
        f"{n_exempt} acknowledged, {len(files) - n_admitted - n_exempt} unaccounted"
    )


def self_test() -> list[str]:
    """Negative tests on a throwaway tree, mirroring docs-layout-check.py."""
    errors: list[str] = []
    tmp = Path(tempfile.mkdtemp(prefix="coverage-"))
    try:
        (tmp / LIB).mkdir()
        (tmp / "research").mkdir()
        (tmp / LIB / "A.lean").write_text("theorem a : True := by trivial\n", encoding="utf-8")
        (tmp / LIB / "B.lean").write_text("theorem b : True := by trivial\n", encoding="utf-8")
        exempt = {"schema": SCHEMA, "exemptions": [
            {"module": "HummblFormalization/B.lean", "reason": "fixture", "owner": "test", "tracking": "none"},
        ]}
        (tmp / EXEMPTIONS).write_text(json.dumps(exempt), encoding="utf-8")
        admitted = {"HummblFormalization/A.lean"}

        if check(tmp, admitted):
            errors.append(f"fully covered fixture was rejected: {check(tmp, admitted)}")

        found = check(tmp, set())
        if not any("HummblFormalization/A.lean" in e for e in found):
            errors.append("unlisted module was not detected")

        (tmp / LIB / "A.lean").write_text("theorem a : True := by sorry\n", encoding="utf-8")
        if not any("sorry" in e for e in check(tmp, admitted)):
            errors.append("planted sorry was not detected")

        exempt["exemptions"].append(
            {"module": "HummblFormalization/Z.lean", "reason": "fixture", "owner": "test", "tracking": "none"}
        )
        (tmp / EXEMPTIONS).write_text(json.dumps(exempt), encoding="utf-8")
        if not any("stale exemptions" in e for e in check(tmp, admitted)):
            errors.append("stale exemption was not detected")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return errors


def main(argv: list[str] | None = None) -> int:
    self_errors = self_test()
    if self_errors:
        return fail("self-test:\n  " + "\n  ".join(self_errors))

    errors = check()
    if errors:
        return fail("\n  ".join(errors))
    print(f"COVERAGE OK: {summarize()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
