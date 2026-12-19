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

import re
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

# Clauses describing a past license state must not pose as the current
# claim; sentences containing these markers are dropped before
# classification. Text is flattened to one line first so wrapped license
# wording still matches, and sentence splits require trailing whitespace so
# the decimal in "2.0" and parens like ") was" do not fragment a clause.
_HISTORICAL = ("previously", "formerly", "prior to", "historically",
               "no longer", "superseded", "was licensed", "were licensed",
               "originally", "used to be")
_SENTENCE_SPLIT = re.compile(r"(?<=[.!?])\s+")
# Dual requires MIT and Apache named near each other; BOTH keywords carry
# the (?<![-\w]) guard so LICENSE-MIT / LICENSE-APACHE filenames do not count.
_DUAL_RE = re.compile(
    r"(?<![-\w])mit\b.{0,60}?(?<![-\w])apache\b"
    r"|(?<![-\w])apache\b.{0,60}?(?<![-\w])mit\b")


def fail(msg: str) -> int:
    print(f"LICENSE CHECK FAIL: {msg}", file=sys.stderr)
    return 1


def _current_sentences(text: str) -> list[str]:
    flat = re.sub(r"\s+", " ", text.lower())
    return [
        s for s in _SENTENCE_SPLIT.split(flat)
        if not any(h in s for h in _HISTORICAL)
    ]


def family_of(text: str) -> str | None:
    sentences = _current_sentences(text)
    # Dual must be claimed within a single sentence: co-occurrence across
    # sentence boundaries ("Licensed under Apache-2.0. Dependencies use MIT")
    # is not a dual grant.
    if any(_DUAL_RE.search(s) for s in sentences):
        return "dual"
    lowered = " ".join(sentences)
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
    cases = {
        "MIT License or the Apache License, Version 2.0": "dual",
        "Proprietary - all rights reserved. Previously MIT OR Apache-2.0": "proprietary",
        "Proprietary. Previously dual-licensed under MIT OR Apache-2.0": "proprietary",
        "Apache License\nVersion 2.0, January 2004\nwithout limitation of rights": "apache-2.0",
        "The MIT OR Apache-2.0 license was previously used.": None,
        "Proprietary - all rights reserved. See LICENSE-MIT and LICENSE-APACHE.": "proprietary",
        "MIT OR LICENSE-APACHE": "apache-2.0",
        "Apache License, Version 2.0\n\nLicensed under the MIT\nLicense terms": "dual",
        "MIT OR Apache-2.0 (see LICENSE) was previously proprietary.": None,
        "Licensed under Apache-2.0. Dependencies use MIT.": "apache-2.0",
        "Apache License Version 2.0 ... submitted works ... limitation of rights": "apache-2.0",
    }
    for text, want in cases.items():
        got = family_of(text)
        if got != want:
            errors.append(f"family_of({text[:40]!r}) = {got!r}, want {want!r}")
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
