#!/usr/bin/env python3
"""License summaries must agree with LICENSE. Stdlib only. No network.

`LICENSE` is the operative instrument; the "## License" lines in README.md and
SECURITY.md are claims about it. This check fails when a summary names a
different license family than LICENSE, so a silent mismatch (Apache 2.0 in the
docs, proprietary on disk) cannot recur.

Usage:
  python scripts/check_license.py
"""
from __future__ import annotations

import shutil
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUMMARIES = ("README.md", "SECURITY.md")

# family -> substrings that identify it in LICENSE and in a summary line
FAMILIES = {
    "proprietary": ("proprietary", "all rights reserved"),
    "apache-2.0": ("apache",),
    "mit": ("mit license",),
}

# Phrases that assert an actual license grant rather than mention one.
_GRANT = ("licensed under", "dual-licensed", "dual licensed",
          "released under", "distributed under")


def fail(msg: str) -> int:
    print(f"LICENSE CHECK FAIL: {msg}", file=sys.stderr)
    return 1


def family_of(text: str) -> str | None:
    lowered = text.lower()
    if "mit" in lowered and "apache" in lowered:
        # Dual only when no proprietary claim competes, or when an
        # affirmative grant phrase accompanies the dual mention — a
        # historical "previously MIT OR Apache-2.0" must not mask a
        # current proprietary claim.
        proprietary = any(n in lowered for n in FAMILIES["proprietary"])
        if not proprietary or any(g in lowered for g in _GRANT):
            return "dual"
    for family, needles in FAMILIES.items():
        if any(n in lowered for n in needles):
            return family
    return None


def license_section(markdown: str) -> str | None:
    lines = markdown.splitlines()
    for i, line in enumerate(lines):
        if line.strip().lower() == "## license":
            body: list[str] = []
            for later in lines[i + 1:]:
                if later.startswith("## "):
                    break
                body.append(later)
            return "\n".join(body)
    return None


def check(root: Path = ROOT) -> list[str]:
    lic = root / "LICENSE"
    if not lic.is_file():
        return ["missing LICENSE"]
    family = family_of(lic.read_text(encoding="utf-8"))
    if family is None:
        return ["LICENSE matches no known license family"]

    errors: list[str] = []
    for name in SUMMARIES:
        path = root / name
        if not path.is_file():
            errors.append(f"missing {name}")
            continue
        section = license_section(path.read_text(encoding="utf-8"))
        if section is None:
            errors.append(f"{name}: no '## License' section")
            continue
        claimed = family_of(section)
        if claimed != family:
            errors.append(f"{name}: claims {claimed!r} but LICENSE is {family!r}")
    return errors


def self_test() -> list[str]:
    """Negative tests on a throwaway tree, mirroring docs-layout-check.py."""
    errors: list[str] = []
    if family_of("MIT License or the Apache License, Version 2.0") != "dual":
        errors.append("equivalent dual-license wording was not classified as dual")
    if family_of("Proprietary - all rights reserved. Previously MIT OR Apache-2.0") != "proprietary":
        errors.append("historical dual-license mention masked a proprietary claim")
    tmp = Path(tempfile.mkdtemp(prefix="license-"))
    try:
        prop = "Copyright (c) 2026. All rights reserved. Proprietary and confidential.\n"
        apache = "Apache License\nVersion 2.0, January 2004\n"
        (tmp / "LICENSE").write_text(prop, encoding="utf-8")
        for name in SUMMARIES:
            (tmp / name).write_text("## License\n\nProprietary - all rights reserved.\n", encoding="utf-8")
        if check(tmp):
            errors.append(f"matching fixture was rejected: {check(tmp)}")

        (tmp / "README.md").write_text("## License\n\nApache 2.0\n", encoding="utf-8")
        if not any("README.md" in e for e in check(tmp)):
            errors.append("summary mismatch was not detected")

        (tmp / "LICENSE").write_text(apache, encoding="utf-8")
        if not any("SECURITY.md" in e for e in check(tmp)):
            errors.append("LICENSE change was not reflected in the check")

        (tmp / "LICENSE").write_text("Some unheard-of terms.\n", encoding="utf-8")
        if not any("no known license family" in e for e in check(tmp)):
            errors.append("unknown LICENSE family was not detected")

        (tmp / "LICENSE").write_text(prop, encoding="utf-8")
        (tmp / "SECURITY.md").write_text("no license heading\n", encoding="utf-8")
        if not any("no '## License' section" in e for e in check(tmp)):
            errors.append("missing section was not detected")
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
    print("LICENSE OK: README.md and SECURITY.md summaries agree with LICENSE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
