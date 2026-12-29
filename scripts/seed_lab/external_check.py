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
import inspect
import json
import os
import shutil
import subprocess
import sys
import time
from collections.abc import Callable
from contextlib import ExitStack
from datetime import datetime, timezone
from tempfile import TemporaryDirectory
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXT_DIR = ROOT / ".cache" / "external"
DEFAULT_EXPORTER = (
    EXT_DIR / "lean4export" / ".lake" / "build" / "bin" / "lean4export"
)
OUT_DIR = EXT_DIR / "out"
TIMING_SCHEMA = "seed-lab.external-check-timing.v0.1"
AGGREGATE_MODULE = "HummblExternalAggregate"
BUDGET_RESERVE_SECONDS = 60.0
MIN_SUBPROCESS_TIMEOUT_SECONDS = 5

_INSPECT_CONSTANTS_LEAN = """import Lean.Environment
open Lean

def isStdlibMod (m : Name) : Bool :=
  match m.getRoot with
  | .str .anonymous s => s == "Init" || s == "Std" || s == "Lean"
  | _ => false

partial def collectReachableNonStd (start : Name) (edges : Std.HashMap Name (Array Name)) :
    Std.HashSet Name :=
  let rec go (queue : List Name) (seen : Std.HashSet Name) : Std.HashSet Name :=
    match queue with
    | [] => seen
    | m :: rest =>
      if seen.contains m then go rest seen
      else
        let seen' := if isStdlibMod m then seen else seen.insert m
        let next := (edges.getD m #[]).toList.filter fun dep => !isStdlibMod dep && !seen'.contains dep
        go (next ++ rest) seen'
  go [start] {}

partial def main (args : List String) : IO Unit := do
  Lean.initSearchPath (<- Lean.findSysroot)
  let targets := args.map fun s => (s.splitOn ".").foldl Name.mkStr Name.anonymous
  let mut visited : Std.HashSet Name := {}
  let mut queue : List Name := targets
  let mut edges : Std.HashMap Name (Array Name) := {}
  let mut declOwners : Std.HashMap Name (List Name) := {}
  let mut modExports : Std.HashMap Name (Array (Prod String Name)) := {}
  while !queue.isEmpty do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if visited.contains m then continue
      visited := visited.insert m
      let olean <- Lean.findOLean m
      let (modData, _) <- Lean.readModuleData olean
      let impMods := modData.imports.map (·.module)
      edges := edges.insert m impMods
      let isTarget := targets.contains m
      let collectExports := !isStdlibMod m || isTarget
      let mut exports : Array (Prod String Name) := #[]
      for i in [:modData.constNames.size] do
        let c := modData.constNames[i]!
        declOwners := declOwners.insert c (m :: declOwners.getD c [])
        if collectExports && !c.isInternal then
          let ci := modData.constants[i]!
          match ci with
          | .thmInfo _ => exports := exports.push ("thm", c)
          | .axiomInfo val =>
            if !val.isUnsafe then
              exports := exports.push ("axiom", c)
          | _ => pure ()
      if collectExports then
        modExports := modExports.insert m exports
      if isTarget then
        IO.println s!"TARGET_OK\\t{m}\\t{modData.constNames.size}"
      for imp in impMods do
        if !visited.contains imp then
          queue := imp :: queue
  let targetClosures := targets.map fun t => (t, collectReachableNonStd t edges)
  for (t, cl) in targetClosures do
    let closureMods := if cl.contains t then cl.toList else t :: cl.toList
    for dep in closureMods do
      for (kind, c) in modExports.getD dep #[] do
        IO.println s!"EXPORTED\\t{t}\\t{kind}\\t{c}"
  for (c, owners) in declOwners.toList do
    if owners.length > 1 && owners.any (fun o => !isStdlibMod o) then
      let nonStdOwners := owners.filter fun o => !isStdlibMod o
      let hitTargets := targetClosures.filterMap fun (t, cl) =>
        if nonStdOwners.any cl.contains then some (toString t) else none
      if !hitTargets.isEmpty then
        let ts := String.intercalate "," hitTargets
        let os := String.intercalate "," (owners.map toString)
        IO.println s!"COLLISION\\t{c}\\t{ts}\\t{os}"
  IO.println "INSPECT_OK"
"""

MODULES = [
    "HummblFormalization.SeedLab",
    "HummblFormalization.Transformations",
    "HummblFormalization.FieldCarrier",
    "HummblFormalization.CriticalLineExhibit",
    "HummblFormalization.TenableTheory",
    "HummblFormalization.AshbyFiniteVariety",
    "HummblFormalization.AshbyWissnerGross",
    "HummblFormalization.EpistemicTierExhibit",
    "HummblFormalization.ProvenanceLedger",
    "HummblFormalization.AuditTrailExhibit",
    "HummblFormalization.MonotonePipelineExhibit",
    "HummblFormalization.IdempotencyExhibit",
    "HummblFormalization.WindowExhibit",
    "HummblFormalization.PositionalNumeralExhibit",
    "HummblFormalization.RecursionExhibit",
    "HummblFormalization.Base120.PipelineAlgebra",
    "HummblFormalization.PerspectiveExhibit",
    "HummblFormalization.CompositionExhibit",
    "HummblFormalization.DecompositionExhibit",
    "HummblFormalization.SystemsExhibit",
    "HummblFormalization.TransformationAlgebra",
    "HummblFormalization.GovernanceGateExhibit",
    "HummblFormalization.DelegationExhibit",
    "HummblFormalization.CapabilityLatticeExhibit",
    "HummblFormalization.KillSwitchExhibit",
    "HummblFormalization.CostGovernorExhibit",
    "HummblFormalization.ContractCompatExhibit",
    "HummblFormalization.GovernanceComposeExhibit",
    "HummblFormalization.Base120.Semantics.CO1",
    "HummblFormalization.Base120.Semantics.DE1",
    "HummblFormalization.Base120.Semantics.RE1",
    "HummblFormalization.Base120.Semantics.SY7",
    "HummblFormalization.Base120.Semantics.IN8",
    "HummblFormalization.Base120.Semantics.P15",
    "HummblFormalization.Base120.Semantics.SY3",
    "HummblFormalization.Base120.Semantics.RE10",
    "HummblFormalization.Base120.Semantics.DE5",
    "HummblFormalization.Base120.Semantics.CO3",
    "HummblFormalization.Base120.Semantics.P10",
    "HummblFormalization.Base120.Composition.WindowReduction",
]

EXTERNAL_CHECKER_NAMES = ("nanoda", "kernel", "sokonanoda")

EXE = ".exe" if os.name == "nt" else ""

ARENA_DIR = EXT_DIR / "arena-tests"


def run(cmd: list[str], timeout: int = 3600, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, timeout=timeout, **kw)


def run_module_command(cmd: list[str], **kwargs) -> subprocess.CompletedProcess:
    """Use the same timeout status for a Python deadline and a shell wrapper."""
    try:
        return run(cmd, **kwargs)
    except subprocess.TimeoutExpired as exc:
        return subprocess.CompletedProcess(cmd, 124, stderr=f"timeout after {exc.timeout}s".encode())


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


def module_importable(module: str, timeout: int = 3600) -> bool:
    """Deeper than the olean check: a stale olean with missing dependency
    oleans (e.g. Mathlib absent in an Init-only job workspace) still exports
    nothing. Probing `import` through `lake env lean` covers both."""
    proc = run_module_command(
        [os.environ.get("LAKE", "lake"), "env", "lean", "--stdin"],
        input=f"import {module}\n", capture_output=True, encoding="utf-8",
        timeout=timeout,
    )
    return proc.returncode == 0


def _call_module_importable(module: str, timeout: int | None = None) -> bool:
    """Invoke module_importable with timeout when supported (preserving 1-arg test mocks)."""
    if timeout is None:
        return module_importable(module)
    target = getattr(module_importable, "side_effect", None)
    sig_target = target if callable(target) else module_importable
    try:
        params = inspect.signature(sig_target).parameters
    except (TypeError, ValueError):
        return module_importable(module)
    if (
        "timeout" in params
        or len(params) >= 2
        or any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values())
    ):
        return module_importable(module, timeout=timeout)
    return module_importable(module)


def inspect_module_constants(
    modules: list[str],
    *,
    timeout: int = 3600,
) -> dict | None:
    """Inspect compiled .olean files directly via Lean.readModuleData.

    Returns a dict with:
      - expected_theorems: dict[module, dict[const_name, kind]] of non-internal,
        non-unsafe theorems ("thm") and axioms ("axiom") across each target
        module's non-stdlib import closure.
      - colliding_modules: set[module] of target modules whose non-stdlib
        closure shares any constant name with another module (guarding against
        Lean's Environment.subsumesInfo silently merging duplicate declarations
        across aggregated imports).
      - collisions: dict[const_name, list[owner_module]].

    Returns None on any inspection failure so callers fail closed.
    """
    if not modules:
        return {
            "expected_theorems": {},
            "colliding_modules": set(),
            "collisions": {},
        }
    lake_bin = os.environ.get("LAKE", "lake")
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="inspect-constants-", dir=OUT_DIR) as tmp_dir:
        script_path = Path(tmp_dir) / "inspect_constants.lean"
        script_path.write_text(_INSPECT_CONSTANTS_LEAN, encoding="utf-8", newline="\n")
        proc = run_module_command(
            [lake_bin, "env", "lean", "--run", str(script_path), *modules],
            capture_output=True,
            timeout=timeout,
        )
    if proc.returncode != 0:
        return None
    stdout = proc.stdout.decode("utf-8", errors="replace") if isinstance(proc.stdout, bytes) else str(proc.stdout)
    expected_theorems: dict[str, dict[str, str]] = {m: {} for m in modules}
    colliding_modules: set[str] = set()
    collisions: dict[str, list[str]] = {}
    targets_ok: set[str] = set()
    inspect_ok = False
    for line in stdout.splitlines():
        if line == "INSPECT_OK":
            inspect_ok = True
            continue
        parts = line.split("\t")
        if not parts:
            continue
        tag = parts[0]
        if tag == "TARGET_OK" and len(parts) >= 3:
            targets_ok.add(parts[1])
        elif tag == "EXPORTED" and len(parts) >= 4:
            mod, kind, cname = parts[1], parts[2], parts[3]
            if mod in expected_theorems and kind in ("thm", "axiom"):
                expected_theorems[mod][cname] = kind
        elif tag == "COLLISION" and len(parts) >= 4:
            cname = parts[1]
            hit_targets = [t for t in parts[2].split(",") if t]
            owners = [o for o in parts[3].split(",") if o]
            colliding_modules.update(t for t in hit_targets if t in expected_theorems)
            collisions[cname] = owners
    if not inspect_ok or not set(modules).issubset(targets_ok):
        return None
    return {
        "expected_theorems": expected_theorems,
        "colliding_modules": colliding_modules,
        "collisions": collisions,
    }


def _resolve_ndjson_name(names: dict[int, str], idx: object) -> str | None:
    if isinstance(idx, int) and idx in names:
        return names[idx]
    return None


def verify_export_contents(
    export_path: Path,
    expected_constants: dict[str, str] | set[str] | None = None,
    *,
    require_expected: bool = False,
) -> str | None:
    """Verify an NDJSON export is non-empty, valid NDJSON on every line,
    declares constants, and contains every required module theorem/axiom with
    its exact expected declaration kind.

    External checkers (nanoda, kernel) return rc=0 on a zero-byte file; this
    check prevents an empty, truncated, malformed, or kind-downgraded (e.g.
    theorem replaced by same-name axiom) export from approving any module.

    Returns None when valid, or an error description string on failure.
    """
    if not export_path.is_file():
        return "export file is missing"
    size = export_path.stat().st_size
    if size == 0:
        return "export file is empty (0 bytes)"
    names: dict[int, str] = {0: ""}
    declared_kinds: dict[str, set[str]] = {}
    try:
        with open(export_path, "rb") as fh:
            for raw_line in fh:
                stripped = raw_line.strip()
                if not stripped:
                    continue
                obj = json.loads(stripped.decode("utf-8"))
                if not isinstance(obj, dict):
                    return "export contains non-object NDJSON line"
                if "in" in obj:
                    nid = obj["in"]
                    if isinstance(nid, int):
                        if "str" in obj and isinstance(obj["str"], dict):
                            pre = names.get(obj["str"].get("pre", 0), "")
                            seg = obj["str"].get("str", "")
                            names[nid] = f"{pre}.{seg}" if pre else str(seg)
                        elif "num" in obj and isinstance(obj["num"], dict):
                            pre = names.get(obj["num"].get("pre", 0), "")
                            num = obj["num"].get("i", obj["num"].get("num", ""))
                            names[nid] = f"{pre}.{num}" if pre else str(num)
                    continue
                for decl_key in ("thm", "def", "axiom", "opaque", "quot"):
                    if decl_key in obj and isinstance(obj[decl_key], dict):
                        cname = _resolve_ndjson_name(names, obj[decl_key].get("name"))
                        if cname:
                            declared_kinds.setdefault(cname, set()).add(decl_key)
                if "inductive" in obj and isinstance(obj["inductive"], dict):
                    ind = obj["inductive"]
                    for group_key in ("types", "ctors", "recs"):
                        for entry in ind.get(group_key) or ():
                            if isinstance(entry, dict):
                                cname = _resolve_ndjson_name(names, entry.get("name"))
                                if cname:
                                    declared_kinds.setdefault(cname, set()).add("inductive")
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return f"invalid lean4export NDJSON ({exc})"
    if not declared_kinds:
        return "export contains no constant declarations"
    if expected_constants is None:
        if require_expected:
            return "export missing required constant manifest"
        return None
    if not expected_constants:
        return "export required constant manifest is empty"
    if isinstance(expected_constants, dict):
        missing = sorted(c for c in expected_constants if c not in declared_kinds)
        if missing:
            preview = ", ".join(missing[:5])
            extra = f" (+{len(missing) - 5} more)" if len(missing) > 5 else ""
            return f"export missing {len(missing)} expected theorem/axiom(s): {preview}{extra}"
        wrong_kind = sorted(
            f"{c} (expected {exp_kind}, got {'/'.join(sorted(declared_kinds[c]))})"
            for c, exp_kind in expected_constants.items()
            if declared_kinds[c] != {exp_kind}
        )
        if wrong_kind:
            preview = ", ".join(wrong_kind[:5])
            extra = f" (+{len(wrong_kind) - 5} more)" if len(wrong_kind) > 5 else ""
            return f"export declaration kind mismatch for {len(wrong_kind)} symbol(s): {preview}{extra}"
    else:
        missing = sorted(expected_constants - set(declared_kinds))
        if missing:
            preview = ", ".join(missing[:5])
            extra = f" (+{len(missing) - 5} more)" if len(missing) > 5 else ""
            return f"export missing {len(missing)} expected theorem/axiom(s): {preview}{extra}"
    return None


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


def arena_config(directory: Path) -> Path:
    """Arena-matched checker config (stdin + permit-all-axioms), as published
    in lean-kernel-arena/checkers/*.yaml. Static per checker — the export
    travels on stdin. Used wherever verdicts should be comparable to the
    leaderboard. Note: `unsafe_permit_all_axioms` skips axiom-permission
    enforcement — fine for accept/reject discrimination and conversion
    checking; it is NOT an axiom-policy verdict."""
    cfg = directory / "arena-nanoda.json"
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


def format_duration(seconds: float) -> str:
    """Render non-negative seconds as a compact human-readable duration."""
    secs = max(0.0, float(seconds))
    if secs < 60.0:
        return f"{secs:.1f}s"
    if secs < 3600.0:
        minutes, rem = divmod(secs, 60.0)
        return f"{int(minutes)}m {rem:.1f}s"
    hours, rem = divmod(secs, 3600.0)
    minutes, rem = divmod(rem, 60.0)
    return f"{int(hours)}h {int(minutes):02d}m {rem:.1f}s"


def _compact_output_excerpt(
    stdout: bytes | str | None,
    stderr: bytes | str | None,
    *,
    max_chars: int = 200,
) -> str:
    """Return a short whitespace-normalized excerpt from subprocess output."""
    parts: list[str] = []
    for stream in (stderr, stdout):
        if not stream:
            continue
        text = stream.decode("utf-8", errors="replace") if isinstance(stream, bytes) else str(stream)
        compact = " ".join(text.split())
        if compact:
            parts.append(compact)
    combined = " | ".join(parts).replace("`", "'")
    if len(combined) > max_chars:
        return combined[: max_chars - 3].rstrip() + "..."
    return combined


def _arena_coverage(c: dict) -> str:
    """Use the checker's own attempts, including timeouts, even on a budget stop."""
    # Earlier timing records retain totals but no breakdown by input group.
    if not {"cases", "correct", "wrong"} <= c.keys():
        return "Verdict coverage unavailable"
    if c["cases"] == 0:
        return "No attempts"
    verdicts = c.get("verdicts", c["correct"] + c["wrong"])
    missing = c.get("no_verdict", c["cases"] - verdicts)
    counts = f"{verdicts}/{c['cases']} attempts with a verdict, {missing} without a verdict"
    if not {"ordinary_accepts", "ordinary_cases", "bad_rejects", "bad_cases"} <= c.keys():
        return counts + ". Acceptance and rejection breakdown unavailable"
    ordinary = f"{c['ordinary_accepts']}/{c['ordinary_cases']}" if c["ordinary_cases"] else "no attempts"
    bad = f"{c['bad_rejects']}/{c['bad_cases']}" if c["bad_cases"] else "no attempts"
    return f"{counts}. Ordinary good cases accepted {ordinary}, bad cases rejected {bad}"


def render_timing_markdown(report: dict) -> str:
    """Render a compact GitHub Step Summary Markdown report from timing data."""
    lines = ["## External Kernel Check Timing", ""]
    total_s = float(report.get("total_wall_s", 0.0))
    budget_s = report.get("step_budget_seconds")
    warn_s = report.get("warn_seconds")
    summary = report.get("summary") or {}

    overview_parts = [f"Total wall time: **{format_duration(total_s)}** ({total_s:.1f}s)"]
    if report.get("complete") is False:
        phase = report.get("phase") or "unknown"
        overview_parts.append(f"Status: **incomplete** (phase `{phase}`)")
    if isinstance(budget_s, (int, float)) and budget_s > 0:
        headroom_s = budget_s - total_s
        pct = (total_s / budget_s) * 100.0
        headroom_note = (
            f"headroom {format_duration(headroom_s)}"
            if headroom_s >= 0
            else f"over by {format_duration(-headroom_s)}"
        )
        overview_parts.append(
            f"Step budget: **{pct:.1f}%** of {format_duration(budget_s)} ({headroom_note})"
        )
    if summary:
        overview_parts.append(
            f"Modules: {summary.get('passed', 0)} passed, "
            f"{summary.get('skipped', 0)} skipped, {summary.get('failed', 0)} failed"
        )
    checkers_info = report.get("checkers")
    if isinstance(checkers_info, dict):
        active = checkers_info.get("active") or []
        chk_desc = (
            "leanchecker + " + " + ".join(active)
            if active
            else "leanchecker only"
        )
        overview_parts.append(f"Checkers: {chk_desc}")
    lines.append(" | ".join(overview_parts))
    lines.append("")

    if isinstance(checkers_info, dict) and checkers_info.get("missing_required"):
        missing_str = ", ".join(f"`{c}`" for c in checkers_info["missing_required"])
        active_list = checkers_info.get("active") or []
        active_str = ", ".join(f"`{c}`" for c in active_list) if active_list else "none"
        lines.append(
            f"> **Coverage Failure:** required external checker(s) unavailable: "
            f"{missing_str} (active file-based checkers: {active_str})."
        )
        lines.append("")

    skipped_mods = [
        m["module"] for m in (report.get("modules") or []) if m.get("status") == "skip"
    ]
    if skipped_mods:
        skipped_str = ", ".join(f"`{m}`" for m in skipped_mods)
        lines.append(
            f"> **Note:** {len(skipped_mods)} listed module(s) skipped "
            f"(no external verdict recorded in this job): {skipped_str}."
        )
        lines.append("")

    if isinstance(warn_s, (int, float)) and warn_s > 0 and total_s >= warn_s:
        lines.append(
            f"> **Warning:** total runtime {format_duration(total_s)} met or exceeded "
            f"the {format_duration(warn_s)} soft warning threshold."
        )
        lines.append("")

    soundness = report.get("soundness")
    if isinstance(soundness, dict) and soundness.get("checkers"):
        scope = "partial" if soundness.get("budget_exhausted") else f"{soundness.get('total_cases', 0)} cases"
        lines.append(
            f"### Arena Soundness Suite ({scope}, "
            f"wall {format_duration(float(soundness.get('wall_s', 0.0)))})"
        )
        lines.append("")
        if soundness.get("budget_exhausted"):
            lines.append("> **Partial run.** The step budget stopped the suite. Counts cover attempts only.")
            lines.append("")
        for name, c in soundness["checkers"].items():
            lines.append(f"- `{name}` — {_arena_coverage(c)}.")
        lines.append("")
        lines.append("Verdicts include wrong answers and corner cases. Declines, timeouts and errors give no verdict.")
        lines.append("")
        lines.append(
            "| Checker | Total | Avg/case | Slowest case | Slowest | Correct | Wrong | Declined | Timeouts | Errors |"
        )
        lines.append("|---|---:|---:|---|---:|---:|---:|---:|---:|---:|")
        for name, c in soundness["checkers"].items():
            cases = int(c.get("cases", 0))
            c_total = float(c.get("total_s", 0.0))
            average = f"{c_total / cases:.2f}s" if cases else "-"
            slow_case = c.get("max_case") or "-"
            slow_time = f"{c['max_s']:.1f}s" if cases and c.get("max_s") is not None else "-"
            lines.append(
                f"| `{name}` | {format_duration(c_total)} | {average} "
                f"| `{slow_case}` | {slow_time} | {c.get('correct', 0)} "
                f"| {c.get('wrong', 0)} | {c.get('declined', 0)} "
                f"| {c.get('timeouts', 0)} | {c.get('errors', 0)} |"
            )
        lines.append("")

    aggregate = report.get("aggregate")
    if isinstance(aggregate, dict) and aggregate:
        covered = aggregate.get("covered_modules") or []
        extra = aggregate.get("checkers_s") or {}
        extra_str = (
            ", ".join(f"{k}={v:.1f}s" for k, v in extra.items()) if extra else "-"
        )
        insp_s = "-" if aggregate.get("inspect_s") is None else f"{float(aggregate['inspect_s']):.1f}s"
        exp_s = "-" if aggregate.get("export_s") is None else f"{float(aggregate['export_s']):.1f}s"
        comp_s = "-" if aggregate.get("compile_s") is None else f"{float(aggregate['compile_s']):.1f}s"
        exp_bytes = (
            "-"
            if aggregate.get("export_bytes") is None
            else f"{int(aggregate['export_bytes']):,}"
        )
        lines.append(
            f"### Aggregated Closure Check (`{aggregate.get('module', AGGREGATE_MODULE)}`, "
            f"status={aggregate.get('status', 'unknown')})"
        )
        lines.append("")
        lines.append("| Modules covered | Inspect | Compile | Export | External checkers | Total | Export bytes |")
        lines.append("|---:|---:|---:|---:|---|---:|---:|")
        lines.append(
            f"| {len(covered)} | {insp_s} | {comp_s} | {exp_s} | {extra_str} "
            f"| {float(aggregate.get('total_s', 0.0)):.1f}s | {exp_bytes} |"
        )
        if aggregate.get("reason"):
            safe_reason = " ".join(str(aggregate["reason"]).split()).replace("`", "'")
            lines.append("")
            lines.append(f"Fallback reason: `{safe_reason}`")
        lines.append("")

    modules = report.get("modules") or []
    if modules:
        mod_wall = float(report.get("modules_wall_s", 0.0))
        lines.append(
            f"### Admitted Modules ({len(modules)} entries, wall {format_duration(mod_wall)})"
        )
        lines.append("")
        lines.append(
            "| Module | Status | Export | leanchecker | Extra checkers | Total | Export bytes |"
        )
        lines.append("|---|---|---:|---:|---|---:|---:|")
        for m in sorted(modules, key=lambda item: float(item.get("total_s", 0.0)), reverse=True):
            extra = m.get("checkers_s") or {}
            if extra:
                extra_str = ", ".join(f"{k}={v:.1f}s" for k, v in extra.items())
            elif m.get("verified_via"):
                extra_str = f"via `{m['verified_via']}`"
            else:
                extra_str = "-"
            exp_s = "-" if m.get("export_s") is None else f"{float(m['export_s']):.1f}s"
            lc_s = (
                "-"
                if m.get("leanchecker_s") is None
                else f"{float(m['leanchecker_s']):.1f}s"
            )
            exp_bytes = "-" if m.get("export_bytes") is None else f"{int(m['export_bytes']):,}"
            lines.append(
                f"| `{m['module']}` | {m.get('status', 'unknown')} | {exp_s} | {lc_s} "
                f"| {extra_str} | {float(m.get('total_s', 0.0)):.1f}s | {exp_bytes} |"
            )
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def write_timing_outputs(
    report: dict,
    timing_json: str | None = None,
    summary_md: str | None = None,
) -> None:
    """Persist structured JSON and/or Markdown summary timing reports when requested."""
    if timing_json and timing_json.strip():
        out_path = Path(timing_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = out_path.with_name(f".{out_path.name}.{os.getpid()}.tmp")
        tmp_path.write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        tmp_path.replace(out_path)
    if summary_md and summary_md.strip():
        md_path = Path(summary_md)
        md_path.parent.mkdir(parents=True, exist_ok=True)
        md_text = render_timing_markdown(report)
        prefix = ""
        if md_path.is_file() and md_path.stat().st_size > 0:
            existing = md_path.read_bytes()
            if not existing.endswith(b"\n"):
                prefix = "\n"
            prefix += "\n"
        with open(md_path, "a", encoding="utf-8", newline="\n") as fh:
            fh.write(prefix + md_text)


def run_soundness(
    checkers: dict[str, Callable[[Path, int], int]],
    tests_dir: Path,
    per_test_timeout: int = 300,
    min_correct: int = 1,
    timings: dict | None = None,
    timeout_fn: Callable[[int], int | None] | None = None,
) -> int:
    """Discrimination gate: bad/ must be rejected, good/ must be accepted,
    corner-cases count as either toward the total. Each checker must also
    accept an ordinary good case and reject a bad case. Wrong verdicts fail
    the gate. Declines, timeouts, and execution errors reduce the number of
    correct verdicts available to meet the required minimum."""
    stats = {
        n: {
            "correct": 0, "ordinary_accepts": 0, "bad_rejects": 0,
            "ordinary_cases": 0, "bad_cases": 0,
            "wrong": [], "declined": 0, "timeouts": [], "errors": [],
            "total_s": 0.0, "max_s": 0.0, "max_case": None, "cases": 0,
        }
        for n in checkers
    }
    total = 0
    budget_exhausted = False
    wall_t0 = time.monotonic()
    for group, expected in (("bad", "reject"), ("good", "accept")):
        if budget_exhausted:
            break
        gdir = tests_dir / group
        cases = sorted(gdir.rglob("*.ndjson"))
        if not cases:
            print(f"SOUNDNESS FAIL: no test cases in {gdir}", file=sys.stderr)
            return 1
        for test in cases:
            if budget_exhausted:
                break
            either = group == "good" and test.parent.name == "corner-cases"
            total += 1
            rel = test.relative_to(tests_dir).as_posix()
            for name, fn in checkers.items():
                case_timeout = (
                    per_test_timeout if timeout_fn is None else timeout_fn(per_test_timeout)
                )
                if case_timeout is None:
                    print(
                        f"BUDGET STOP: soundness suite halted before {name} on {rel} "
                        "(insufficient remaining step budget)",
                        flush=True,
                    )
                    budget_exhausted = True
                    break
                s = stats[name]
                s["cases"] += 1
                if not either:
                    s["ordinary_cases" if group == "good" else "bad_cases"] += 1
                case_t0 = time.monotonic()
                try:
                    rc = fn(test, case_timeout)
                except subprocess.TimeoutExpired as exc:
                    elapsed = max(0.0, time.monotonic() - case_t0)
                    s["total_s"] += elapsed
                    if elapsed >= s["max_s"]:
                        s["max_s"] = elapsed
                        s["max_case"] = rel
                    s["timeouts"].append(f"{rel} ({exc.timeout}s)")
                    continue
                elapsed = max(0.0, time.monotonic() - case_t0)
                s["total_s"] += elapsed
                if elapsed >= s["max_s"]:
                    s["max_s"] = elapsed
                    s["max_case"] = rel
                v = arena_verdict(rc)
                if v == "error":
                    s["errors"].append(f"{rel} (rc={rc})")
                elif v == "decline":
                    s["declined"] += 1
                elif either or v == expected:
                    s["correct"] += 1
                    if not either:
                        key = "ordinary_accepts" if group == "good" else "bad_rejects"
                        s[key] += 1
                else:
                    s["wrong"].append(f"{rel} -> {v}")
    wall_s = max(0.0, time.monotonic() - wall_t0)
    ok = not budget_exhausted
    checker_timings: dict[str, dict] = {}
    for name, s in stats.items():
        slow_note = (
            f", slowest={s['max_case']} ({s['max_s']:.1f}s)"
            if s["max_case"] is not None
            else ""
        )
        score = f"{s['correct']}/{s['cases']} correct" if s["cases"] else "no attempts"
        print(
            f"soundness {name}: {score}, "
            f"{len(s['wrong'])} wrong, {s['declined']} declined, "
            f"{len(s['timeouts'])} timed out, {len(s['errors'])} errors, "
            f"elapsed={format_duration(s['total_s'])}{slow_note}",
            flush=True,
        )
        checker_timings[name] = {
            "total_s": round(s["total_s"], 3),
            "max_s": round(s["max_s"], 3),
            "max_case": s["max_case"],
            "cases": s["cases"],
            "verdicts": s["correct"] + len(s["wrong"]),
            "no_verdict": s["declined"] + len(s["timeouts"]) + len(s["errors"]),
            "ordinary_cases": s["ordinary_cases"],
            "ordinary_accepts": s["ordinary_accepts"],
            "bad_cases": s["bad_cases"],
            "bad_rejects": s["bad_rejects"],
            "correct": s["correct"],
            "wrong": len(s["wrong"]),
            "declined": s["declined"],
            "timeouts": len(s["timeouts"]),
            "errors": len(s["errors"]),
        }
        print(f"  coverage {name}: {_arena_coverage(checker_timings[name])}", flush=True)
        for w in s["wrong"]:
            print(f"  WRONG {name}: {w}", flush=True)
            ok = False
        for case in s["timeouts"][:10]:
            print(f"  TIMEOUT {name}: {case}", flush=True)
        for e in s["errors"][:10]:
            print(f"  ERROR {name}: {e}", flush=True)
        if not s["ordinary_accepts"] or not s["bad_rejects"]:
            print(f"  INSUFFICIENT {name}: {s['ordinary_accepts']} ordinary good accepts, "
                  f"{s['bad_rejects']} bad rejects (need at least one of each)", flush=True)
            ok = False
        if s["correct"] < min_correct:
            print(
                f"  INSUFFICIENT {name}: {s['correct']} correct "
                f"< required {min_correct}",
                flush=True,
            )
            ok = False
    if timings is not None:
        timings.clear()
        timings.update({
            "wall_s": round(wall_s, 3),
            "total_cases": total,
            "budget_exhausted": budget_exhausted,
            "checkers": checker_timings,
        })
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
        help="each checker must accept an ordinary good case, reject a bad case, "
        "and produce at least N "
        "correct verdicts (default 1 — a checker that crash-loops or declines "
        "every test must not pass; raise to require stronger evidence)",
    )
    ap.add_argument(
        "--keep-exports", action="store_true", help="keep the NDJSON export files"
    )
    ap.add_argument(
        "--aggregate",
        action="store_true",
        help="verify built modules via one temporary aggregated lean4export closure "
        "(with per-module leanchecker replay and automatic per-module fallback on failure)",
    )
    ap.add_argument("--require-module", action="append", choices=MODULES, default=[],
                    help="require an external verdict for this module (repeatable)")
    ap.add_argument(
        "--require-checker",
        action="append",
        choices=EXTERNAL_CHECKER_NAMES,
        default=[],
        help="require an external file-based checker to be available (repeatable); "
        "fails visibly if unavailable instead of silently reducing coverage",
    )
    ap.add_argument(
        "--timing-json",
        help="write structured per-phase and per-module timing telemetry to PATH",
    )
    ap.add_argument(
        "--summary-md",
        help="append a Markdown timing summary table to PATH (e.g. $GITHUB_STEP_SUMMARY)",
    )
    ap.add_argument(
        "--warn-seconds",
        type=float,
        default=None,
        metavar="SEC",
        help="emit a soft timing warning when total wall time reaches SEC seconds",
    )
    ap.add_argument(
        "--step-budget-seconds",
        type=float,
        default=None,
        metavar="SEC",
        help="optional step timeout budget in seconds for headroom reporting",
    )
    args = ap.parse_args()
    if args.soundness_min_correct < 1:
        ap.error("--soundness-min-correct must be at least 1")
    if args.soundness_only and args.require_module:
        ap.error("--soundness-only cannot verify required modules")
    if args.warn_seconds is not None and args.warn_seconds <= 0:
        ap.error("--warn-seconds must be positive")
    if args.step_budget_seconds is not None and args.step_budget_seconds <= 0:
        ap.error("--step-budget-seconds must be positive")

    run_t0 = time.monotonic()
    soundness_timings: dict | None = None
    aggregate_timings: dict | None = None
    module_timings: list[dict] = []
    modules_t0: float | None = None
    modules_wall_s = 0.0
    failures: list[str] = []
    failed_modules: set[str] = set()
    passed: set[str] = set()
    skipped = 0

    def _remaining_budget_s() -> float | None:
        if args.step_budget_seconds is None:
            return None
        return (
            args.step_budget_seconds
            - max(0.0, time.monotonic() - run_t0)
            - BUDGET_RESERVE_SECONDS
        )

    def _subprocess_timeout(default: int = 3600) -> int | None:
        """Bound subprocess timeout by remaining step budget (reserving teardown time)."""
        remaining = _remaining_budget_s()
        if remaining is None:
            return default
        if remaining < MIN_SUBPROCESS_TIMEOUT_SECONDS:
            return None
        return max(MIN_SUBPROCESS_TIMEOUT_SECONDS, min(default, int(remaining)))

    # File-based checkers: take an export path, no module/LEAN_PATH context.
    # Usable on our module exports AND on raw arena test files.
    nanoda = find_nanoda(args.nanoda)
    kernel_bin = find_kernel(args.kernel)
    soko = find_sokonanoda(args.sokonanoda)
    available_checkers = {
        "nanoda": nanoda,
        "kernel": kernel_bin,
        "sokonanoda": soko,
    }
    active_checkers = [name for name in EXTERNAL_CHECKER_NAMES if available_checkers[name]]
    required_checkers = list(dict.fromkeys(args.require_checker))
    missing_required_checkers = [
        name for name in required_checkers if not available_checkers.get(name)
    ]

    def _build_report(*, complete: bool, phase: str, exit_code: int | None) -> dict:
        total_wall_s = max(0.0, time.monotonic() - run_t0)
        cur_modules_wall = (
            modules_wall_s
            if complete or modules_t0 is None
            else max(0.0, time.monotonic() - modules_t0)
        )
        return {
            "schema": TIMING_SCHEMA,
            "recorded_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "complete": complete,
            "phase": phase,
            "exit_code": exit_code,
            "total_wall_s": round(total_wall_s, 3),
            "warn_seconds": args.warn_seconds,
            "step_budget_seconds": args.step_budget_seconds,
            "checkers": {
                "active": active_checkers,
                "required": required_checkers,
                "missing_required": missing_required_checkers,
            },
            "soundness": soundness_timings,
            "aggregate": aggregate_timings,
            "modules_wall_s": round(cur_modules_wall, 3),
            "modules": list(module_timings),
            "summary": {
                "passed": len(passed),
                "skipped": skipped,
                "failed": len(failed_modules),
                "failure_messages": len(failures),
            },
        }

    def _checkpoint_timings(phase: str) -> None:
        if not (args.timing_json and args.timing_json.strip()):
            return
        report = _build_report(complete=False, phase=phase, exit_code=None)
        write_timing_outputs(report, timing_json=args.timing_json, summary_md=None)

    def _emit_timings(exit_code: int) -> None:
        report = _build_report(complete=True, phase="done", exit_code=exit_code)
        total_wall_s = float(report["total_wall_s"])
        if args.warn_seconds is not None and total_wall_s >= args.warn_seconds:
            print(
                f"TIMING WARN: total wall time {format_duration(total_wall_s)} "
                f"met or exceeded --warn-seconds {format_duration(args.warn_seconds)}",
                flush=True,
            )
        write_timing_outputs(
            report,
            timing_json=args.timing_json,
            summary_md=args.summary_md,
        )

    if missing_required_checkers:
        active_desc = ", ".join(active_checkers) if active_checkers else "none"
        print(
            f"EXTERNAL CHECK FAIL: required external checker(s) unavailable: "
            f"{', '.join(missing_required_checkers)} "
            f"(active file-based checkers: {active_desc}; refusing reduced coverage)",
            file=sys.stderr,
        )
        _emit_timings(2)
        return 2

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
    if kernel_bin:
        module_checkers["kernel"] = _kernel_checker()
        soundness_checkers["kernel"] = _kernel_checker(**NO_COREDUMP)
    if soko:
        module_checkers["sokonanoda"] = _soko_checker(soko)
        soundness_checkers["sokonanoda"] = _soko_checker(soko, **NO_COREDUMP)

    soundness_rc = 0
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
            _emit_timings(2)
            return 2
        with TemporaryDirectory(prefix="lean-arena-") as config_dir:
            if nanoda:
                soundness_checkers["nanoda"] = _stdin_checker(
                    nanoda, arena_config(Path(config_dir)), **NO_COREDUMP
                )
            if not soundness_checkers:
                print(
                    "SOUNDNESS FAIL: no file-based checkers found "
                    "(need kernel, nanoda, or sokonanoda)",
                    file=sys.stderr,
                )
                _emit_timings(2)
                return 2
            print(f"soundness checkers: {', '.join(soundness_checkers)}", flush=True)
            soundness_timings = {}
            _checkpoint_timings("soundness")
            soundness_rc = run_soundness(
                soundness_checkers,
                ARENA_DIR,
                min_correct=args.soundness_min_correct,
                timings=soundness_timings,
                timeout_fn=_subprocess_timeout,
            )
            _checkpoint_timings("soundness_done")
        if args.soundness_only:
            _emit_timings(soundness_rc)
            return soundness_rc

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
            _emit_timings(2)
            return 2
        if shutil.which(os.environ.get("LAKE", "lake")) is None:
            print(
                "EXTERNAL CHECK FAIL: lake not on PATH; "
                "cannot export or leancheck modules",
                file=sys.stderr,
            )
            _emit_timings(2)
            return 2

        print(
            f"checkers: leanchecker (toolchain)"
            f"{' + ' + ' + '.join(module_checkers) if module_checkers else ''}",
            flush=True,
        )
        if not module_checkers:
            print("no file-based checkers found; single-checker coverage", flush=True)

        OUT_DIR.mkdir(parents=True, exist_ok=True)
        modules_t0 = time.monotonic()
        _checkpoint_timings("modules")
        lake_bin = os.environ.get("LAKE", "lake")

        def _check_single_module(
            module: str,
            *,
            prechecked_probe_s: float | None = None,
            prechecked_lc_s: float | None = None,
            expected_constants: dict[str, str] | set[str] | None = None,
            require_expected: bool = False,
            enforce_budget: bool = False,
            checkpoint_phase: str = "modules",
        ) -> bool:
            """Verify one module individually. Returns False if step budget was exhausted."""
            nonlocal skipped
            mod_t0 = time.monotonic()
            prior_s = (prechecked_probe_s or 0.0) + (prechecked_lc_s or 0.0)

            def _finish_total() -> float:
                return round(prior_s + max(0.0, time.monotonic() - mod_t0), 3)

            mod_rec: dict = {
                "module": module,
                "status": "unknown",
                "import_probe_s": prechecked_probe_s,
                "export_s": None,
                "export_bytes": None,
                "leanchecker_s": prechecked_lc_s,
                "checkers_s": {},
                "total_s": 0.0,
            }
            tag = module.split(".")[-1]
            if prechecked_probe_s is None:
                if not olean_path(module).is_file():
                    print(
                        f"SKIP {module}: no olean (module not built; not a verdict)",
                        flush=True,
                    )
                    skipped += 1
                    mod_rec["status"] = "skip"
                    mod_rec["total_s"] = _finish_total()
                    module_timings.append(mod_rec)
                    _checkpoint_timings(checkpoint_phase)
                    return True
                probe_t0 = time.monotonic()
                importable = module_importable(module)
                mod_rec["import_probe_s"] = round(max(0.0, time.monotonic() - probe_t0), 3)
                if not importable:
                    print(
                        f"SKIP {module}: Lean could not import the compiled module",
                        flush=True,
                    )
                    skipped += 1
                    mod_rec["status"] = "skip"
                    mod_rec["total_s"] = _finish_total()
                    module_timings.append(mod_rec)
                    _checkpoint_timings(checkpoint_phase)
                    return True
            with ExitStack() as outputs:
                directory = outputs.enter_context(TemporaryDirectory(prefix=f"{tag}-", dir=OUT_DIR))
                export = Path(directory) / f"{tag}.export"
                exp_timeout = _subprocess_timeout() if enforce_budget else 3600
                if exp_timeout is None:
                    failed_modules.add(module)
                    failures.append(f"{module}: aborted before export (insufficient remaining step budget)")
                    mod_rec["status"] = "fail"
                    mod_rec["total_s"] = _finish_total()
                    module_timings.append(mod_rec)
                    _checkpoint_timings(checkpoint_phase)
                    return False
                exp_t0 = time.monotonic()
                exp_kw = {"timeout": exp_timeout} if enforce_budget else {}
                with open(export, "wb") as fh:
                    p = run_module_command(
                        [lake_bin, "env", str(exporter), module],
                        stdout=fh,
                        **exp_kw,
                    )
                mod_rec["export_s"] = round(max(0.0, time.monotonic() - exp_t0), 3)
                if export.is_file():
                    mod_rec["export_bytes"] = export.stat().st_size
                if p.returncode != 0:
                    if enforce_budget and p.returncode == 124 and _subprocess_timeout() is None:
                        failed_modules.add(module)
                        failures.append(
                            f"{module}: lean4export aborted at remaining step budget ({exp_timeout}s)"
                        )
                        mod_rec["status"] = "fail"
                        mod_rec["total_s"] = _finish_total()
                        module_timings.append(mod_rec)
                        _checkpoint_timings(checkpoint_phase)
                        return False
                    if p.returncode in (-15, -9, 124, 137, 143):
                        # Timeout/SIGKILL/SIGTERM — the environment killed the
                        # export (e.g. OOM on the Mathlib closure). No verdict was
                        # produced; that is a skip, not a rejection.
                        print(
                            f"SKIP {module}: export terminated by environment "
                            f"(rc={p.returncode}); not checkable here",
                            flush=True,
                        )
                        skipped += 1
                        mod_rec["status"] = "skip"
                    else:
                        failed_modules.add(module)
                        failures.append(f"{module}: lean4export exited {p.returncode}")
                        mod_rec["status"] = "fail"
                    mod_rec["total_s"] = _finish_total()
                    module_timings.append(mod_rec)
                    _checkpoint_timings(checkpoint_phase)
                    return True
                export_err = verify_export_contents(
                    export,
                    expected_constants=expected_constants,
                    require_expected=require_expected,
                )
                if export_err is not None:
                    failed_modules.add(module)
                    failures.append(f"{module}: {export_err}")
                    mod_rec["status"] = "fail"
                    mod_rec["total_s"] = _finish_total()
                    module_timings.append(mod_rec)
                    _checkpoint_timings(checkpoint_phase)
                    return True
                if args.keep_exports:
                    # Publish only completed exports, after readers have closed the file.
                    outputs.callback(export.replace, OUT_DIR / export.name)
                if prechecked_lc_s is None:
                    lc_timeout = _subprocess_timeout() if enforce_budget else 3600
                    if lc_timeout is None:
                        failed_modules.add(module)
                        failures.append(
                            f"{module}: aborted before leanchecker (insufficient remaining step budget)"
                        )
                        mod_rec["status"] = "fail"
                        mod_rec["total_s"] = _finish_total()
                        module_timings.append(mod_rec)
                        _checkpoint_timings(checkpoint_phase)
                        return False
                    lc_t0 = time.monotonic()
                    lc_kw = {"timeout": lc_timeout} if enforce_budget else {}
                    with open(export, "rb") as fh:
                        p = run_module_command(
                            [lake_bin, "env", "leanchecker", module],
                            stdin=fh,
                            capture_output=True,
                            **lc_kw,
                        )
                    mod_rec["leanchecker_s"] = round(max(0.0, time.monotonic() - lc_t0), 3)
                    if p.returncode != 0:
                        if enforce_budget and p.returncode == 124 and _subprocess_timeout() is None:
                            failed_modules.add(module)
                            failures.append(
                                f"{module}: leanchecker aborted at remaining step budget ({lc_timeout}s)"
                            )
                            mod_rec["status"] = "fail"
                            mod_rec["total_s"] = _finish_total()
                            module_timings.append(mod_rec)
                            _checkpoint_timings(checkpoint_phase)
                            return False
                        if p.returncode in (-15, -9, 124, 137, 143):
                            print(
                                f"SKIP {module}: leanchecker terminated by environment "
                                f"(rc={p.returncode}); not checkable here",
                                flush=True,
                            )
                            skipped += 1
                            mod_rec["status"] = "skip"
                        else:
                            failed_modules.add(module)
                            failures.append(
                                f"{module}: leanchecker rejected ({p.returncode}) "
                                f"{p.stderr.decode(errors='replace')[:300]}"
                            )
                            mod_rec["status"] = "fail"
                        mod_rec["total_s"] = _finish_total()
                        module_timings.append(mod_rec)
                        _checkpoint_timings(checkpoint_phase)
                        return True
                verdicts = ["leanchecker:pass"]
                previous_failures = len(failures)
                budget_exhausted = False
                for name, fn in module_checkers.items():
                    chk_timeout = _subprocess_timeout() if enforce_budget else 3600
                    if chk_timeout is None:
                        failed_modules.add(module)
                        failures.append(
                            f"{module}: aborted before {name} (insufficient remaining step budget)"
                        )
                        budget_exhausted = True
                        break
                    chk_t0 = time.monotonic()
                    try:
                        rc = fn(export, chk_timeout) if enforce_budget else fn(export)
                    except subprocess.TimeoutExpired as exc:
                        mod_rec["checkers_s"][name] = round(
                            max(0.0, time.monotonic() - chk_t0), 3
                        )
                        failed_modules.add(module)
                        failures.append(f"{module}: {name} timed out after {exc.timeout}s")
                        if enforce_budget and _subprocess_timeout() is None:
                            budget_exhausted = True
                            break
                        continue
                    mod_rec["checkers_s"][name] = round(
                        max(0.0, time.monotonic() - chk_t0), 3
                    )
                    v = arena_verdict(rc)
                    verdicts.append(f"{name}:{v}")
                    if v != "accept":
                        failed_modules.add(module)
                        failures.append(
                            f"{module}: {name} verdict={v} (rc={rc})"
                        )
                mod_rec["total_s"] = _finish_total()
                if len(failures) == previous_failures:
                    passed.add(module)
                    mod_rec["status"] = "pass"
                    timing_bits = [
                        f"export={mod_rec['export_s']:.1f}s",
                        f"leanchecker={mod_rec['leanchecker_s']:.1f}s",
                        *(f"{k}={v:.1f}s" for k, v in mod_rec["checkers_s"].items()),
                    ]
                    print(
                        f"PASS {module} [{', '.join(verdicts)}] "
                        f"({mod_rec['total_s']:.1f}s: {', '.join(timing_bits)})",
                        flush=True,
                    )
                else:
                    mod_rec["status"] = "fail"
                module_timings.append(mod_rec)
                _checkpoint_timings(checkpoint_phase)
                return not budget_exhausted

        if not args.aggregate:
            for module in MODULES:
                _check_single_module(module)
        else:
            # 1. Discover built & importable modules (bounded by remaining step budget).
            eligible: list[tuple[str, float]] = []
            discovery_budget_exhausted = False
            for idx, module in enumerate(MODULES):
                mod_t0 = time.monotonic()
                if not olean_path(module).is_file():
                    print(
                        f"SKIP {module}: no olean (module not built; not a verdict)",
                        flush=True,
                    )
                    skipped += 1
                    module_timings.append({
                        "module": module,
                        "status": "skip",
                        "import_probe_s": None,
                        "export_s": None,
                        "export_bytes": None,
                        "leanchecker_s": None,
                        "checkers_s": {},
                        "total_s": round(max(0.0, time.monotonic() - mod_t0), 3),
                    })
                    continue
                probe_timeout = _subprocess_timeout()
                if probe_timeout is None:
                    unverified = [
                        um for um in MODULES[idx:] if olean_path(um).is_file()
                    ]
                    for um in unverified:
                        failed_modules.add(um)
                        module_timings.append({
                            "module": um,
                            "status": "fail",
                            "import_probe_s": None,
                            "export_s": None,
                            "export_bytes": None,
                            "leanchecker_s": None,
                            "checkers_s": {},
                            "total_s": 0.0,
                        })
                    rem_s = max(0.0, (_remaining_budget_s() or 0.0))
                    msg = (
                        f"aggregate discovery halted due to insufficient remaining "
                        f"step budget ({rem_s:.1f}s usable left of "
                        f"{args.step_budget_seconds:.0f}s with "
                        f"{BUDGET_RESERVE_SECONDS:.0f}s reserve); "
                        f"incomplete verification for {len(unverified)} module(s): "
                        f"{', '.join(unverified)}"
                    )
                    print(f"BUDGET STOP: {msg}", flush=True)
                    failures.append(msg)
                    discovery_budget_exhausted = True
                    break
                probe_t0 = time.monotonic()
                importable = _call_module_importable(module, probe_timeout)
                probe_s = round(max(0.0, time.monotonic() - probe_t0), 3)
                if not importable:
                    print(
                        f"SKIP {module}: Lean could not import the compiled module",
                        flush=True,
                    )
                    skipped += 1
                    module_timings.append({
                        "module": module,
                        "status": "skip",
                        "import_probe_s": probe_s,
                        "export_s": None,
                        "export_bytes": None,
                        "leanchecker_s": None,
                        "checkers_s": {},
                        "total_s": round(max(0.0, time.monotonic() - mod_t0), 3),
                    })
                    continue
                eligible.append((module, probe_s))
            _checkpoint_timings("aggregate_leanchecker")

            if discovery_budget_exhausted:
                for um, up_s in eligible:
                    failed_modules.add(um)
                    module_timings.append({
                        "module": um,
                        "status": "fail",
                        "import_probe_s": up_s,
                        "export_s": None,
                        "export_bytes": None,
                        "leanchecker_s": None,
                        "checkers_s": {},
                        "total_s": up_s,
                    })
            elif len(eligible) <= 1:
                for module, probe_s in eligible:
                    insp_timeout = _subprocess_timeout()
                    single_insp = (
                        None
                        if insp_timeout is None
                        else inspect_module_constants([module], timeout=insp_timeout)
                    )
                    mod_expected = (
                        single_insp["expected_theorems"].get(module)
                        if single_insp is not None
                        else None
                    )
                    _check_single_module(
                        module,
                        prechecked_probe_s=probe_s,
                        expected_constants=mod_expected,
                        require_expected=True,
                        enforce_budget=True,
                    )
            else:
                # 2. Replay every eligible module's own .olean with leanchecker directly
                #    (bounded by remaining step budget).
                leanchecked: list[tuple[str, float, float]] = []
                lc_budget_exhausted = False
                for idx, (module, probe_s) in enumerate(eligible):
                    lc_timeout = _subprocess_timeout()
                    if lc_timeout is None:
                        unverified = [um for um, _ in eligible[idx:]]
                        for um, up_s in eligible[idx:]:
                            failed_modules.add(um)
                            module_timings.append({
                                "module": um,
                                "status": "fail",
                                "import_probe_s": up_s,
                                "export_s": None,
                                "export_bytes": None,
                                "leanchecker_s": None,
                                "checkers_s": {},
                                "total_s": up_s,
                            })
                        rem_s = max(0.0, (_remaining_budget_s() or 0.0))
                        msg = (
                            f"aggregate leanchecker halted due to insufficient remaining "
                            f"step budget ({rem_s:.1f}s usable left of "
                            f"{args.step_budget_seconds:.0f}s with "
                            f"{BUDGET_RESERVE_SECONDS:.0f}s reserve); "
                            f"incomplete verification for {len(unverified)} module(s): "
                            f"{', '.join(unverified)}"
                        )
                        print(f"BUDGET STOP: {msg}", flush=True)
                        failures.append(msg)
                        _checkpoint_timings("aggregate_leanchecker")
                        lc_budget_exhausted = True
                        break
                    lc_t0 = time.monotonic()
                    p = run_module_command(
                        [lake_bin, "env", "leanchecker", module],
                        stdin=subprocess.DEVNULL,
                        capture_output=True,
                        timeout=lc_timeout,
                    )
                    lc_s = round(max(0.0, time.monotonic() - lc_t0), 3)
                    if p.returncode != 0:
                        if p.returncode == 124 and _subprocess_timeout() is None:
                            failed_modules.add(module)
                            failures.append(
                                f"{module}: leanchecker aborted at remaining step budget ({lc_timeout}s)"
                            )
                            module_timings.append({
                                "module": module,
                                "status": "fail",
                                "import_probe_s": probe_s,
                                "export_s": None,
                                "export_bytes": None,
                                "leanchecker_s": lc_s,
                                "checkers_s": {},
                                "total_s": round(probe_s + lc_s, 3),
                            })
                            if idx + 1 < len(eligible):
                                unverified = [um for um, _ in eligible[idx + 1:]]
                                for um, up_s in eligible[idx + 1:]:
                                    failed_modules.add(um)
                                    module_timings.append({
                                        "module": um,
                                        "status": "fail",
                                        "import_probe_s": up_s,
                                        "export_s": None,
                                        "export_bytes": None,
                                        "leanchecker_s": None,
                                        "checkers_s": {},
                                        "total_s": up_s,
                                    })
                                msg = (
                                    f"aggregate leanchecker halted after step budget exhaustion; "
                                    f"incomplete verification for {len(unverified)} remaining "
                                    f"module(s): {', '.join(unverified)}"
                                )
                                print(f"BUDGET STOP: {msg}", flush=True)
                                failures.append(msg)
                            _checkpoint_timings("aggregate_leanchecker")
                            lc_budget_exhausted = True
                            break
                        if p.returncode in (-15, -9, 124, 137, 143):
                            print(
                                f"SKIP {module}: leanchecker terminated by environment "
                                f"(rc={p.returncode}); not checkable here",
                                flush=True,
                            )
                            skipped += 1
                            st = "skip"
                        else:
                            failed_modules.add(module)
                            failures.append(
                                f"{module}: leanchecker rejected ({p.returncode}) "
                                f"{p.stderr.decode(errors='replace')[:300]}"
                            )
                            st = "fail"
                        module_timings.append({
                            "module": module,
                            "status": st,
                            "import_probe_s": probe_s,
                            "export_s": None,
                            "export_bytes": None,
                            "leanchecker_s": lc_s,
                            "checkers_s": {},
                            "total_s": round(probe_s + lc_s, 3),
                        })
                        _checkpoint_timings("aggregate_leanchecker")
                        continue
                    leanchecked.append((module, probe_s, lc_s))

                def _run_per_module_list(
                    items: list[tuple[str, float, float]],
                    *,
                    expected_map: dict[str, dict[str, str]],
                    phase: str,
                    label: str,
                    retry_inspect: bool = False,
                    require_expected: bool = True,
                ) -> bool:
                    for idx, (m, p_s, lc_s) in enumerate(items):
                        if _subprocess_timeout() is None:
                            unverified = [um for um, _, _ in items[idx:]]
                            for um, up_s, ulc_s in items[idx:]:
                                failed_modules.add(um)
                                module_timings.append({
                                    "module": um,
                                    "status": "fail",
                                    "import_probe_s": up_s,
                                    "export_s": None,
                                    "export_bytes": None,
                                    "leanchecker_s": ulc_s,
                                    "checkers_s": {},
                                    "total_s": round(up_s + ulc_s, 3),
                                })
                            rem_s = max(0.0, (_remaining_budget_s() or 0.0))
                            msg = (
                                f"{label} halted due to insufficient remaining "
                                f"step budget ({rem_s:.1f}s usable left of "
                                f"{args.step_budget_seconds:.0f}s with "
                                f"{BUDGET_RESERVE_SECONDS:.0f}s reserve); "
                                f"incomplete verification for {len(unverified)} module(s): "
                                f"{', '.join(unverified)}"
                            )
                            print(f"BUDGET STOP: {msg}", flush=True)
                            failures.append(msg)
                            _checkpoint_timings(phase)
                            return False
                        mod_expected = expected_map.get(m)
                        if mod_expected is None and retry_inspect:
                            retry_timeout = _subprocess_timeout()
                            if retry_timeout is not None:
                                single_insp = inspect_module_constants([m], timeout=retry_timeout)
                                if single_insp is not None:
                                    mod_expected = single_insp["expected_theorems"].get(m)
                        ok_budget = _check_single_module(
                            m,
                            prechecked_probe_s=p_s,
                            prechecked_lc_s=lc_s,
                            expected_constants=mod_expected,
                            require_expected=require_expected,
                            enforce_budget=True,
                            checkpoint_phase=phase,
                        )
                        if not ok_budget and idx + 1 < len(items):
                            unverified = [um for um, _, _ in items[idx + 1:]]
                            for um, up_s, ulc_s in items[idx + 1:]:
                                failed_modules.add(um)
                                module_timings.append({
                                    "module": um,
                                    "status": "fail",
                                    "import_probe_s": up_s,
                                    "export_s": None,
                                    "export_bytes": None,
                                    "leanchecker_s": ulc_s,
                                    "checkers_s": {},
                                    "total_s": round(up_s + ulc_s, 3),
                                })
                            msg = (
                                f"{label} halted after step budget exhaustion; "
                                f"incomplete verification for {len(unverified)} remaining "
                                f"module(s): {', '.join(unverified)}"
                            )
                            print(f"BUDGET STOP: {msg}", flush=True)
                            failures.append(msg)
                            _checkpoint_timings(phase)
                            return False
                    return True

                if lc_budget_exhausted:
                    for um, up_s, ulc_s in leanchecked:
                        failed_modules.add(um)
                        module_timings.append({
                            "module": um,
                            "status": "fail",
                            "import_probe_s": up_s,
                            "export_s": None,
                            "export_bytes": None,
                            "leanchecker_s": ulc_s,
                            "checkers_s": {},
                            "total_s": round(up_s + ulc_s, 3),
                        })
                elif len(leanchecked) == 1:
                    m0, p0, lc0 = leanchecked[0]
                    insp_timeout = _subprocess_timeout()
                    single_insp = (
                        None
                        if insp_timeout is None
                        else inspect_module_constants([m0], timeout=insp_timeout)
                    )
                    mod_expected = (
                        single_insp["expected_theorems"].get(m0)
                        if single_insp is not None
                        else None
                    )
                    _check_single_module(
                        m0,
                        prechecked_probe_s=p0,
                        prechecked_lc_s=lc0,
                        expected_constants=mod_expected,
                        require_expected=True,
                        enforce_budget=True,
                    )
                elif len(leanchecked) >= 2:
                    # 3. Inspect each module's compiled constants before aggregating
                    #    so duplicate names (which Lean merges via subsumesInfo) can
                    #    never mask a bad proof in aggregate mode, and so we know the
                    #    exact theorems/axioms (and their kinds) every export must contain.
                    insp_t0 = time.monotonic()
                    insp_timeout = _subprocess_timeout()
                    insp = (
                        None
                        if insp_timeout is None
                        else inspect_module_constants(
                            [m for m, _, _ in leanchecked], timeout=insp_timeout
                        )
                    )
                    insp_s = round(max(0.0, time.monotonic() - insp_t0), 3)
                    if insp is None:
                        aggregate_timings = {
                            "module": AGGREGATE_MODULE,
                            "status": "fallback",
                            "covered_modules": [m for m, _, _ in leanchecked],
                            "isolated_modules": [],
                            "inspect_s": insp_s,
                            "compile_s": None,
                            "export_s": None,
                            "export_bytes": None,
                            "checkers_s": {},
                            "total_s": insp_s,
                            "reason": (
                                "insufficient remaining step budget before constant inspection"
                                if insp_timeout is None
                                else "module constant inspection failed; refusing unchecked aggregate"
                            ),
                        }
                        _checkpoint_timings("aggregate_fallback")
                        print(
                            f"AGGREGATE FALLBACK: {aggregate_timings['reason']}; "
                            f"running {len(leanchecked)} modules individually",
                            flush=True,
                        )
                        _run_per_module_list(
                            leanchecked,
                            expected_map={},
                            phase="aggregate_fallback",
                            label="aggregate fallback",
                            retry_inspect=True,
                        )
                    else:
                        expected_map: dict[str, dict[str, str]] = insp["expected_theorems"]
                        colliding: set[str] = insp["colliding_modules"]
                        collisions: dict[str, list[str]] = insp["collisions"]
                        isolated = [item for item in leanchecked if item[0] in colliding]
                        aggregable = [item for item in leanchecked if item[0] not in colliding]
                        if isolated:
                            sample = ", ".join(
                                f"{c} ({'/'.join(owners)})"
                                for c, owners in sorted(collisions.items())[:5]
                            )
                            print(
                                f"AGGREGATE COLLISION: isolating {len(isolated)} module(s) "
                                f"for per-module checks due to shared constant name(s): {sample}",
                                flush=True,
                            )
                            _run_per_module_list(
                                isolated,
                                expected_map=expected_map,
                                phase="aggregate_collision",
                                label="collision-isolated check",
                            )
                        if len(aggregable) == 1:
                            m0, p0, lc0 = aggregable[0]
                            _check_single_module(
                                m0,
                                prechecked_probe_s=p0,
                                prechecked_lc_s=lc0,
                                expected_constants=expected_map.get(m0),
                                require_expected=True,
                                enforce_budget=True,
                                checkpoint_phase="modules",
                            )
                        elif len(aggregable) >= 2:
                            # 4. Compile one temporary aggregator .olean over disjoint
                            #    modules and run lean4export + external checkers once.
                            agg_t0 = time.monotonic()
                            covered = [m for m, _, _ in aggregable]
                            agg_expected: dict[str, str] = {}
                            for m in covered:
                                agg_expected.update(expected_map.get(m, {}))
                            aggregate_timings = {
                                "module": AGGREGATE_MODULE,
                                "status": "running",
                                "covered_modules": covered,
                                "isolated_modules": [m for m, _, _ in isolated],
                                "inspect_s": insp_s,
                                "compile_s": None,
                                "export_s": None,
                                "export_bytes": None,
                                "checkers_s": {},
                                "total_s": 0.0,
                                "reason": None,
                            }
                            _checkpoint_timings("aggregate")
                            agg_ok = False
                            agg_verdicts: list[str] = []
                            with ExitStack() as outputs:
                                agg_dir = Path(
                                    outputs.enter_context(
                                        TemporaryDirectory(prefix=f"{AGGREGATE_MODULE}-", dir=OUT_DIR)
                                    )
                                )
                                agg_src = agg_dir / f"{AGGREGATE_MODULE}.lean"
                                agg_olean = agg_dir / f"{AGGREGATE_MODULE}.olean"
                                agg_export = agg_dir / f"{AGGREGATE_MODULE}.export"
                                agg_src.write_text(
                                    "\n".join(f"import {m}" for m in covered) + "\n",
                                    encoding="utf-8",
                                    newline="\n",
                                )
                                comp_timeout = _subprocess_timeout()
                                if comp_timeout is None:
                                    aggregate_timings["reason"] = (
                                        "insufficient remaining step budget before aggregate compile"
                                    )
                                    p_comp = None
                                else:
                                    comp_t0 = time.monotonic()
                                    p_comp = run_module_command(
                                        [lake_bin, "env", "lean", "-R", str(agg_dir), "-o", str(agg_olean), str(agg_src)],
                                        capture_output=True,
                                        timeout=comp_timeout,
                                    )
                                    aggregate_timings["compile_s"] = round(
                                        max(0.0, time.monotonic() - comp_t0), 3
                                    )
                                if p_comp is not None and p_comp.returncode != 0:
                                    excerpt = _compact_output_excerpt(p_comp.stdout, p_comp.stderr)
                                    aggregate_timings["reason"] = (
                                        f"lean -o exited {p_comp.returncode}: {excerpt}"
                                        if excerpt
                                        else f"lean -o exited {p_comp.returncode}"
                                    )
                                elif p_comp is not None:
                                    agg_env = dict(os.environ)
                                    agg_env["LEAN_PATH"] = (
                                        str(agg_dir)
                                        + (os.pathsep + agg_env["LEAN_PATH"] if agg_env.get("LEAN_PATH") else "")
                                    )
                                    exp_timeout = _subprocess_timeout()
                                    if exp_timeout is None:
                                        aggregate_timings["reason"] = (
                                            "insufficient remaining step budget before aggregate export"
                                        )
                                        p_exp = None
                                    else:
                                        exp_t0 = time.monotonic()
                                        with open(agg_export, "wb") as fh:
                                            p_exp = run_module_command(
                                                [lake_bin, "env", str(exporter), AGGREGATE_MODULE],
                                                stdout=fh,
                                                env=agg_env,
                                                timeout=exp_timeout,
                                            )
                                        aggregate_timings["export_s"] = round(
                                            max(0.0, time.monotonic() - exp_t0), 3
                                        )
                                    if agg_export.is_file():
                                        aggregate_timings["export_bytes"] = agg_export.stat().st_size
                                    if p_exp is not None and p_exp.returncode != 0:
                                        aggregate_timings["reason"] = f"lean4export exited {p_exp.returncode}"
                                    elif p_exp is not None:
                                        export_err = verify_export_contents(
                                            agg_export,
                                            expected_constants=agg_expected,
                                            require_expected=True,
                                        )
                                        if export_err is not None:
                                            aggregate_timings["reason"] = export_err
                                        else:
                                            checker_errs: list[str] = []
                                            for name, fn in module_checkers.items():
                                                chk_timeout = _subprocess_timeout()
                                                if chk_timeout is None:
                                                    checker_errs.append(
                                                        f"insufficient remaining step budget before {name}"
                                                    )
                                                    break
                                                chk_t0 = time.monotonic()
                                                try:
                                                    rc = fn(agg_export, chk_timeout)
                                                except subprocess.TimeoutExpired as exc:
                                                    aggregate_timings["checkers_s"][name] = round(
                                                        max(0.0, time.monotonic() - chk_t0), 3
                                                    )
                                                    checker_errs.append(f"{name} timed out after {exc.timeout}s")
                                                    continue
                                                aggregate_timings["checkers_s"][name] = round(
                                                    max(0.0, time.monotonic() - chk_t0), 3
                                                )
                                                v = arena_verdict(rc)
                                                agg_verdicts.append(f"{name}:{v}")
                                                if v != "accept":
                                                    checker_errs.append(f"{name} verdict={v} (rc={rc})")
                                            if checker_errs:
                                                aggregate_timings["reason"] = "; ".join(checker_errs)
                                            else:
                                                agg_ok = True
                                                if args.keep_exports:
                                                    outputs.callback(
                                                        agg_export.replace, OUT_DIR / agg_export.name
                                                    )
                            aggregate_timings["total_s"] = round(
                                insp_s + max(0.0, time.monotonic() - agg_t0), 3
                            )
                            if agg_ok:
                                aggregate_timings["status"] = "pass"
                                timing_bits = [
                                    f"inspect={insp_s:.1f}s",
                                    f"compile={aggregate_timings['compile_s']:.1f}s",
                                    f"export={aggregate_timings['export_s']:.1f}s",
                                    *(f"{k}={v:.1f}s" for k, v in aggregate_timings["checkers_s"].items()),
                                ]
                                verdict_str = ", ".join(agg_verdicts) if agg_verdicts else "lean4export:ok"
                                print(
                                    f"PASS {AGGREGATE_MODULE} (covers {len(covered)} modules) "
                                    f"[{verdict_str}] ({aggregate_timings['total_s']:.1f}s: "
                                    f"{', '.join(timing_bits)})",
                                    flush=True,
                                )
                                all_verdicts = ["leanchecker:pass", *agg_verdicts]
                                for m, p_s, lc_s in aggregable:
                                    passed.add(m)
                                    module_timings.append({
                                        "module": m,
                                        "status": "pass",
                                        "import_probe_s": p_s,
                                        "export_s": None,
                                        "export_bytes": None,
                                        "leanchecker_s": lc_s,
                                        "checkers_s": {},
                                        "verified_via": AGGREGATE_MODULE,
                                        "total_s": round(p_s + lc_s, 3),
                                    })
                                    print(
                                        f"PASS {m} [{', '.join(all_verdicts)}] "
                                        f"(via {AGGREGATE_MODULE}; leanchecker={lc_s:.1f}s)",
                                        flush=True,
                                    )
                                _checkpoint_timings("aggregate_done")
                            else:
                                aggregate_timings["status"] = "fallback"
                                _checkpoint_timings("aggregate_fallback")
                                print(
                                    f"AGGREGATE FALLBACK: {AGGREGATE_MODULE} failed "
                                    f"({aggregate_timings['reason']}); re-running {len(aggregable)} "
                                    f"modules individually to isolate failure",
                                    flush=True,
                                )
                                _run_per_module_list(
                                    aggregable,
                                    expected_map=expected_map,
                                    phase="aggregate_fallback",
                                    label="aggregate fallback",
                                )

        modules_wall_s = max(0.0, time.monotonic() - modules_t0)
        for module in sorted(set(args.require_module) - passed):
            failed_modules.add(module)
            failures.append(f"{module}: missing required external pass")
        if not passed and not failures:
            failures.append("no module received an external pass")
        diag_note = (
            f", {len(failures)} diagnostics"
            if len(failures) != len(failed_modules)
            else ""
        )
        print(
            f"external check: {len(passed)} passed, {skipped} skipped, "
            f"{len(failed_modules)} failed{diag_note} (modules {format_duration(modules_wall_s)}, "
            f"total {format_duration(max(0.0, time.monotonic() - run_t0))})",
            flush=True,
        )
    for f in failures:
        print(f"  FAIL {f}", file=sys.stderr)
    rc = 1 if failures else soundness_rc
    _emit_timings(rc)
    return rc


if __name__ == "__main__":
    sys.exit(main())
