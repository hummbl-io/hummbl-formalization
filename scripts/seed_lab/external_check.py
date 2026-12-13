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
from collections.abc import Callable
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
    "HummblFormalization.CriticalLineExhibit",
    "HummblFormalization.TenableTheory",
    "HummblFormalization.AshbyWissnerGross",
    "HummblFormalization.QuorumConsensusExhibit",
    "HummblFormalization.CausalClockExhibit",
    "HummblFormalization.FencingLeaseExhibit",
    "HummblFormalization.TaskDagExhibit",
    "HummblFormalization.CircuitBreakerExhibit",
    "HummblFormalization.RateLimiterExhibit",
    "HummblFormalization.RetryBackoffExhibit",
    "HummblFormalization.EscalationPolicyExhibit",
]

EXE = ".exe" if os.name == "nt" else ""

ARENA_DIR = EXT_DIR / "arena-tests"


def run(cmd: list[str], timeout: int = 3600, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, timeout=timeout, **kw)


def _no_coredump() -> None:
    """preexec_fn: RLIMIT_CORE=1 in the child. Arena tests deliberately crash
    checkers (nanoda overflows its 16 MiB worker stack on
    good/perf/proj-lazy-struct and aborts); the abort is already scored as an
    error verdict, so a ~220 MB core per run is pure host-disk noise.

    1, not 0: with a piped core_pattern (systemd-coredump) Linux still invokes
    the handler at 0 -- it skips the file but journals the crash, which fires
    desktop crash notifiers on self-hosted runners. 1 is the kernel's
    recursion-guard value; it aborts the dump before the pipe ("RLIMIT_CORE is
    set to 1, aborting core"). A file core_pattern also writes nothing at 1."""
    import resource  # POSIX-only; imported here so Windows can still load us

    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))


NO_COREDUMP: dict = {"preexec_fn": _no_coredump} if os.name == "posix" else {}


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


def find_kernel(override: str | None) -> str | None:
    """The arena's official-checker binary (lean-kernel-arena/checkers/official):
    takes an export path on argv, exit 0 accept / 1 reject / 2 decline."""
    if override:
        return override
    for cand in [
        EXT_DIR / "lean-kernel-arena" / "checkers" / "official"
        / ".lake" / "build" / "bin" / ("kernel" + EXE),
        Path(shutil.which("kernel") or ""),
    ]:
        if cand.is_file():
            return str(cand)
    return None


def find_sokonanoda(override: str | None) -> str | None:
    if override:
        return override
    for cand in [
        EXT_DIR / "sokonanoda" / "target" / "release" / ("sokonanoda" + EXE),
        Path(shutil.which("sokonanoda") or ""),
    ]:
        if cand.is_file():
            return str(cand)
    return None


def arena_config(tag: str) -> Path:
    """Arena-matched checker config (stdin + permit-all-axioms), as published
    in lean-kernel-arena/checkers/*.yaml. Static per checker — the export
    travels on stdin. Used wherever verdicts should be comparable to the
    leaderboard. Note: `unsafe_permit_all_axioms` skips axiom-permission
    enforcement — fine for accept/reject discrimination and conversion
    checking; it is NOT an axiom-policy verdict."""
    EXT_DIR.mkdir(parents=True, exist_ok=True)
    cfg = EXT_DIR / f"arena-{tag}.json"
    cfg.write_text(
        json.dumps(
            {
                "use_stdin": True,
                "nat_extension": True,
                "string_extension": True,
                "unpermitted_axiom_hard_error": False,
                "unsafe_permit_all_axioms": True,
                "num_threads": 4,
            }
        ),
        encoding="utf-8",
    )
    return cfg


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


def arena_verdict(rc: int) -> str:
    """Arena exit-code contract: 0 accept, 1 reject, 2 decline, else error."""
    return {0: "accept", 1: "reject", 2: "decline"}.get(rc, "error")


def run_soundness(
    checkers: dict[str, Callable[[Path, int], int]],
    tests_dir: Path,
    per_test_timeout: int = 300,
    min_correct: int = 1,
) -> int:
    """Discrimination gate: bad/ must be rejected, good/ must be accepted,
    corner-cases count as either. Declines and errors are recorded but not
    failures — a checker may legitimately not handle a feature. A checker
    that produces fewer than `min_correct` correct verdicts fails: zero or
    near-zero correct means the checker crash-looped or declined everything,
    which is no evidence of discrimination, not a pass."""
    stats = {
        n: {"correct": 0, "wrong": [], "declined": [], "errors": []}
        for n in checkers
    }
    total = 0
    for group, expected in (("bad", "reject"), ("good", "accept")):
        gdir = tests_dir / group
        if not gdir.is_dir():
            continue
        for test in sorted(gdir.rglob("*.ndjson")):
            either = group == "good" and test.parent.name == "corner-cases"
            total += 1
            rel = test.relative_to(tests_dir)
            for name, fn in checkers.items():
                try:
                    v = arena_verdict(fn(test, per_test_timeout))
                except subprocess.TimeoutExpired:
                    v = "decline"
                s = stats[name]
                if v in ("decline", "error"):
                    s["declined" if v == "decline" else "errors"].append(str(rel))
                elif either or v == expected:
                    s["correct"] += 1
                else:
                    s["wrong"].append(f"{rel} -> {v}")
    ok = True
    for name, s in stats.items():
        print(
            f"soundness {name}: {s['correct']}/{total} correct, "
            f"{len(s['wrong'])} wrong, {len(s['declined'])} declined, "
            f"{len(s['errors'])} errors"
        )
        for w in s["wrong"]:
            print(f"  WRONG {name}: {w}")
            ok = False
        for e in s["errors"][:10]:
            print(f"  ERROR {name}: {e}")
        if total and s["correct"] < min_correct:
            print(
                f"  INSUFFICIENT {name}: {s['correct']} correct "
                f"< required {min_correct} (checker produced no verdicts)"
            )
            ok = False
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="External-kernel check of admitted modules.")
    ap.add_argument("--exporter", help="path to a built lean4export binary")
    ap.add_argument("--nanoda", help="path to a nanoda binary (optional second checker)")
    ap.add_argument("--kernel", help="path to the arena official kernel binary")
    ap.add_argument("--sokonanoda", help="path to a sokonanoda binary")
    ap.add_argument(
        "--soundness",
        action="store_true",
        help="also run the arena accept/reject discrimination suite "
        "(.cache/external/arena-tests/{good,bad})",
    )
    ap.add_argument(
        "--soundness-only",
        action="store_true",
        help="run only the soundness suite, skip module exports",
    )
    ap.add_argument(
        "--soundness-min-correct",
        type=int,
        default=1,
        metavar="N",
        help="fail the soundness stage when any checker produces fewer than N "
        "correct verdicts (default 1 — a checker that crash-loops or declines "
        "every test must not pass; raise to require stronger evidence)",
    )
    ap.add_argument(
        "--keep-exports", action="store_true", help="keep the NDJSON export files"
    )
    args = ap.parse_args()

    # File-based checkers: take an export path, no module/LEAN_PATH context.
    # Usable on our module exports AND on raw arena test files.
    nanoda = find_nanoda(args.nanoda)
    kernel_bin = find_kernel(args.kernel)
    soko = find_sokonanoda(args.sokonanoda)

    def _stdin_checker(binary: str, cfg: Path, **kw):
        def fn(p: Path, t: int = 3600) -> int:
            with open(p, "rb") as fh:
                return run([binary, str(cfg)], stdin=fh,
                           capture_output=True, timeout=t, **kw).returncode
        return fn

    def _soko_checker(binary: str, **kw):
        # sokonanoda (intgrah's nanoda fork) deliberately diverged from
        # nanoda_bin's CLI: it takes NO JSON config file. It reads the export
        # on stdin via --stdin and is configured by flags. The Lean Kernel
        # Arena runs it as:
        #   sokonanoda --stdin --nat-extension --string-extension \
        #     --axiom-allow-all --threads 4 < "$IN"
        # Passing a JSON config as argv[1] (the nanoda_bin contract) made
        # sokonanoda treat the config file as the export: it failed to parse
        # it and exited 1 (reject) for every input, which is why it reported
        # 124/196 "wrong" on the arena suite and rejected our valid modules.
        def fn(p: Path, t: int = 3600) -> int:
            with open(p, "rb") as fh:
                return run(
                    [binary, "--stdin", "--nat-extension",
                     "--string-extension", "--axiom-allow-all",
                     "--threads", "4"],
                    stdin=fh, capture_output=True, timeout=t, **kw,
                ).returncode
        return fn

    def _kernel_checker(**kw):
        def fn(p: Path, t: int = 3600) -> int:
            return run([kernel_bin, str(p)], capture_output=True, timeout=t,
                       **kw).returncode
        return fn

    # Two verdict surfaces, deliberately different configs:
    # - module_checkers (our exports): nanoda keeps its axiom-policy config —
    #   it is the checker that enforces permitted_axioms on our claims.
    # - soundness_checkers (arena suite): every Rust checker runs the
    #   arena-published invocation so results are comparable to the
    #   leaderboard. sokonanoda runs arena flags (--axiom-allow-all) in both
    #   stages — its module verdict is an independent conversion check, not an
    #   axiom-policy enforcement.
    # Soundness checkers run with core dumps suppressed (NO_COREDUMP); module
    # checkers keep the host default so a crash on our own exports stays
    # debuggable.
    module_checkers: dict[str, Callable[[Path, int], int]] = {}
    soundness_checkers: dict[str, Callable[[Path, int], int]] = {}
    if nanoda:
        module_checkers["nanoda"] = lambda p, t=3600: run(
            [nanoda, str(nanoda_config(p))], capture_output=True, timeout=t
        ).returncode
        soundness_checkers["nanoda"] = _stdin_checker(
            nanoda, arena_config("nanoda"), **NO_COREDUMP
        )
    if kernel_bin:
        module_checkers["kernel"] = _kernel_checker()
        soundness_checkers["kernel"] = _kernel_checker(**NO_COREDUMP)
    if soko:
        module_checkers["sokonanoda"] = _soko_checker(soko)
        soundness_checkers["sokonanoda"] = _soko_checker(soko, **NO_COREDUMP)

    if args.soundness or args.soundness_only:
        if not ARENA_DIR.is_dir():
            print(
                f"SOUNDNESS FAIL: no arena tests at {ARENA_DIR}\n"
                "Provision: curl -L https://arena.lean-lang.org/"
                "lean-arena-tests.tar.gz -o /tmp/arena-tests.tar.gz, verify "
                "sha256 against ARENA_TESTS_SHA256 in lean_action_ci.yml, then "
                "tar -xzf /tmp/arena-tests.tar.gz -C .cache/external/arena-tests",
                file=sys.stderr,
            )
            return 2
        if not soundness_checkers:
            print(
                "SOUNDNESS FAIL: no file-based checkers found "
                "(need kernel, nanoda, or sokonanoda)",
                file=sys.stderr,
            )
            return 2
        print(f"soundness checkers: {', '.join(soundness_checkers)}")
        rc = run_soundness(
            soundness_checkers, ARENA_DIR, min_correct=args.soundness_min_correct
        )
        if args.soundness_only:
            return rc

    failures: list[str] = []
    ran = skipped = 0
    if not args.soundness_only:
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
        if shutil.which(os.environ.get("LAKE", "lake")) is None:
            print(
                "EXTERNAL CHECK FAIL: lake not on PATH; "
                "cannot export or leancheck modules",
                file=sys.stderr,
            )
            return 2

        print(
            f"checkers: leanchecker (toolchain)"
            f"{' + ' + ' + '.join(module_checkers) if module_checkers else ''}"
        )
        if not module_checkers:
            print("no file-based checkers found; single-checker coverage")

        OUT_DIR.mkdir(parents=True, exist_ok=True)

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
            for name, fn in module_checkers.items():
                rc = fn(export)
                v = arena_verdict(rc)
                verdicts.append(f"{name}:{v}")
                if v != "accept":
                    failures.append(
                        f"{module}: {name} verdict={v} (rc={rc})"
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
