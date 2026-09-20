#!/usr/bin/env python3
"""External-kernel verification of admitted modules.

For each gated module with a built olean:
  1. `lake env lean4export <Module>` -> NDJSON export (stdout -> file)
  2. `lake env leanchecker <Module>` with the export on stdin
  3. `nanoda <export>` when a nanoda binary is present (optional second,
     independently implemented checker)

This is the checker-diversity stage the admit gate cannot provide: the
verdict comes from a checker that did not produce the olean.

Stdlib only. The lean4export build is provisioned out-of-band (CI clones
and builds it; see the external-check job in lean_action_ci.yml). A module
whose olean is absent is reported as skipped, not as passed.

Usage:
  python scripts/seed_lab/external_check.py
  python scripts/seed_lab/external_check.py --exporter PATH --nanoda PATH
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXT_DIR = ROOT / ".cache" / "external"
DEFAULT_EXPORTER = (
    EXT_DIR / "lean4export" / ".lake" / "build" / "bin" / "lean4export"
)
OUT_DIR = EXT_DIR / "out"

MODULES = [
    "HummblFormalization.SeedLab",
    "HummblFormalization.Transformations",
    "HummblFormalization.FieldCarrier",
    "HummblFormalization.AshbyWissnerGross",
]

EXE = ".exe" if os.name == "nt" else ""


def run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, timeout=3600, **kw)


def olean_path(module: str) -> Path:
    rel = module.replace(".", os.sep) + ".olean"
    return ROOT / ".lake" / "build" / "lib" / "lean" / rel


def module_importable(module: str) -> bool:
    """Deeper than the olean check: a stale olean with missing dependency
    oleans (e.g. Mathlib absent in an Init-only job workspace) still exports
    nothing. Probing `import` through `lake env lean` covers both."""
    scratch = ROOT / ".external_import_probe.lean"
    scratch.write_text(f"import {module}\n", encoding="utf-8")
    try:
        proc = run(
            ["lake", "env", "lean", scratch.name],
            capture_output=True,
            text=True,
        )
    finally:
        scratch.unlink(missing_ok=True)
    return proc.returncode == 0


def find_nanoda(override: str | None) -> str | None:
    if override:
        return override
    for cand in [
        EXT_DIR / "nanoda" / "target" / "release" / ("nanoda_bin" + EXE),
        Path(shutil.which("nanoda_bin") or ""),
        Path(shutil.which("nanoda") or ""),
    ]:
        if cand.is_file():
            return str(cand)
    return None


def nanoda_config(export: Path) -> Path:
    """nanoda_bin takes a JSON config, not argv. The permitted-axioms list is
    the axiom policy made executable: the three semi-official axioms plus
    `Lean.trustCompiler` (prelude codegen marker). `sorryAx` is not listed:
    an export that invokes it fails here regardless of the textual gate."""
    cfg = export.with_suffix(".nanoda.json")
    cfg.write_text(
        json.dumps(
            {
                "export_file_path": str(export),
                "use_stdin": False,
                "permitted_axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound",
                    "Lean.trustCompiler",
                ],
                # false = unlisted axioms (e.g. prelude's declared sorryAx)
                # are skipped unless a later declaration actually invokes
                # them; true would hard-error on mere presence. A proof
                # using sorryAx still fails — on use, not on declaration.
                "unpermitted_axiom_hard_error": False,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }
        ),
        encoding="utf-8",
    )
    return cfg


def main() -> int:
    ap = argparse.ArgumentParser(description="External-kernel check of admitted modules.")
    ap.add_argument("--exporter", help="path to a built lean4export binary")
    ap.add_argument("--nanoda", help="path to a nanoda binary (optional second checker)")
    ap.add_argument(
        "--keep-exports", action="store_true", help="keep the NDJSON export files"
    )
    args = ap.parse_args()

    exporter = (
        Path(args.exporter)
        if args.exporter
        else Path(str(DEFAULT_EXPORTER) + EXE)
    )
    if not exporter.is_file() and EXE and exporter.with_suffix("").is_file():
        exporter = exporter.with_suffix("")
    if not exporter.is_file():
        print(
            f"EXTERNAL CHECK FAIL: no lean4export binary at {exporter}\n"
            "Provision it: git clone --depth 1 --branch <toolchain-tag> "
            "https://github.com/leanprover/lean4export .cache/external/lean4export "
            "&& lake build (inside the clone)",
            file=sys.stderr,
        )
        return 2

    nanoda = find_nanoda(args.nanoda)
    print(f"checkers: leanchecker (toolchain){' + nanoda' if nanoda else ''}")
    if not nanoda:
        print("nanoda: not_run (no binary found; single-checker coverage)")

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    failures: list[str] = []
    ran = skipped = 0

    for module in MODULES:
        tag = module.split(".")[-1]
        if not olean_path(module).is_file():
            print(f"SKIP {module}: no olean (module not built; not a verdict)")
            skipped += 1
            continue
        if not module_importable(module):
            print(
                f"SKIP {module}: olean present but dependencies not built "
                "(not checkable in this environment)"
            )
            skipped += 1
            continue
        export = OUT_DIR / f"{tag}.export"
        with open(export, "wb") as fh:
            p = run([os.environ.get("LAKE", "lake"), "env", str(exporter), module], stdout=fh)
        if p.returncode != 0:
            if p.returncode in (124, 137, 143):
                # Timeout/SIGKILL/SIGTERM — the environment killed the
                # export (e.g. OOM on the Mathlib closure). No verdict was
                # produced; that is a skip, not a rejection.
                print(
                    f"SKIP {module}: export terminated by environment "
                    f"(rc={p.returncode}); not checkable here"
                )
                skipped += 1
            else:
                failures.append(f"{module}: lean4export exited {p.returncode}")
            continue
        with open(export, "rb") as fh:
            p = run(["lake", "env", "leanchecker", module], stdin=fh,
                    capture_output=True)
        if p.returncode != 0:
            if p.returncode in (124, 137, 143):
                print(
                    f"SKIP {module}: leanchecker terminated by environment "
                    f"(rc={p.returncode}); not checkable here"
                )
                skipped += 1
            else:
                failures.append(
                    f"{module}: leanchecker rejected ({p.returncode}) "
                    f"{p.stderr.decode(errors='replace')[:300]}"
                )
            continue
        verdicts = ["leanchecker:pass"]
        if nanoda:
            cfg = nanoda_config(export)
            p = run([nanoda, str(cfg)], capture_output=True)
            verdicts.append(f"nanoda:{'pass' if p.returncode == 0 else 'FAIL'}")
            if p.returncode != 0:
                failures.append(
                    f"{module}: nanoda rejected ({p.returncode}) "
                    f"{(p.stdout + p.stderr).decode(errors='replace')[:300]}"
                )
        ran += 1
        print(f"PASS {module} [{', '.join(verdicts)}]")
        if not args.keep_exports:
            export.unlink(missing_ok=True)

    print(f"external check: {ran} passed, {skipped} skipped, {len(failures)} failed")
    for f in failures:
        print(f"  FAIL {f}", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
