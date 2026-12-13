#!/usr/bin/env python3
"""research/PINS.md must state the pins that the files actually carry.

The document is prose with provenance, so it is not generated. This check
extracts the current-pin claims and compares them with `lean-toolchain`,
`lakefile.toml` (direct requires) and `lake-manifest.json`:

  - the `- String:` line under Lean must equal `lean-toolchain`;
  - every direct dependency's manifest `inputRev` and immutable `rev` must
    appear verbatim somewhere in PINS.md.

Historical mentions of older values are allowed; the check is one-directional
(the document may say more than the files, never less). Stdlib only. No network.

Usage:
  python scripts/check_pins.py
"""
from __future__ import annotations

import json
import re
import shutil
import sys
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PINS = Path("research") / "PINS.md"
TOOLCHAIN_CLAIM = re.compile(r"- String:\s*`([^`]+)`")


def fail(msg: str) -> int:
    print(f"PINS FAIL: {msg}", file=sys.stderr)
    return 1


def read_pins(root: Path) -> str:
    path = root / PINS
    if not path.is_file():
        raise FileNotFoundError(f"missing {PINS.as_posix()}")
    return path.read_text(encoding="utf-8")


def read_toolchain(root: Path) -> str:
    path = root / "lean-toolchain"
    if not path.is_file():
        raise FileNotFoundError("missing lean-toolchain")
    value = path.read_text(encoding="utf-8").strip()
    if not value:
        raise ValueError("lean-toolchain is empty")
    return value


def direct_requires(root: Path) -> list[str]:
    path = root / "lakefile.toml"
    if not path.is_file():
        raise FileNotFoundError("missing lakefile.toml")
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    return [str(req["name"]) for req in data.get("require", []) if "name" in req]


def manifest_pins(root: Path) -> dict[str, tuple[str, str]]:
    path = root / "lake-manifest.json"
    if not path.is_file():
        raise FileNotFoundError("missing lake-manifest.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    pins: dict[str, tuple[str, str]] = {}
    for pkg in data.get("packages", []):
        name = pkg.get("name")
        if isinstance(name, str):
            pins[name] = (str(pkg.get("inputRev", "")), str(pkg.get("rev", "")))
    return pins


def check(root: Path = ROOT) -> list[str]:
    text = read_pins(root)
    errors: list[str] = []

    toolchain = read_toolchain(root)
    match = TOOLCHAIN_CLAIM.search(text)
    if match is None:
        errors.append(f"{PINS.as_posix()}: no '- String:' Lean pin line")
    elif match.group(1) != toolchain:
        errors.append(
            f"{PINS.as_posix()}: Lean pin says {match.group(1)!r}, lean-toolchain is {toolchain!r}"
        )

    pins = manifest_pins(root)
    for name in direct_requires(root):
        if name not in pins:
            errors.append(f"{name}: direct require missing from lake-manifest.json")
            continue
        input_rev, rev = pins[name]
        for field, value in (("inputRev", input_rev), ("rev", rev)):
            if value and value not in text:
                errors.append(
                    f"{PINS.as_posix()}: does not state {name} {field} {value!r}"
                )
    return errors


def self_test() -> list[str]:
    """Negative tests on a throwaway tree, mirroring docs-layout-check.py."""
    errors: list[str] = []
    tmp = Path(tempfile.mkdtemp(prefix="pins-"))
    try:
        (tmp / "research").mkdir()
        (tmp / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
        (tmp / "lakefile.toml").write_text(
            '[[require]]\nname = "mathlib"\nrev = "v4.34.1"\n', encoding="utf-8"
        )
        (tmp / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"name": "mathlib", "inputRev": "v4.34.1", "rev": "a" * 40}]}),
            encoding="utf-8",
        )
        pins = tmp / PINS
        good = (
            "# pins\n\n## Lean\n\n- String: `leanprover/lean4:v4.34.1`\n\n"
            f"## Mathlib\n\n- `inputRev: \"v4.34.1\"`, `rev: \"{'a' * 40}\"`\n"
        )
        pins.write_text(good, encoding="utf-8")
        if check(tmp):
            errors.append(f"matching fixture was rejected: {check(tmp)}")

        pins.write_text(good.replace("v4.34.1", "v4.34.0-rc2", 1), encoding="utf-8")
        if not any("Lean pin" in e for e in check(tmp)):
            errors.append("toolchain drift was not detected")

        pins.write_text(good.replace("a" * 40, "b" * 40), encoding="utf-8")
        if not any("mathlib rev" in e for e in check(tmp)):
            errors.append("mathlib rev drift was not detected")

        pins.write_text("# pins\n", encoding="utf-8")
        if not any("Lean pin" in e for e in check(tmp)):
            errors.append("missing pin lines were not detected")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return errors


def main() -> int:
    self_errors = self_test()
    if self_errors:
        return fail("self-test:\n  " + "\n  ".join(self_errors))
    errors = check()
    if errors:
        return fail("\n  ".join(errors))
    print("PINS OK: research/PINS.md states lean-toolchain and every direct dependency pin")
    return 0


if __name__ == "__main__":
    sys.exit(main())
