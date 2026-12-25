#!/usr/bin/env python3
"""Generate or verify the canonical Lean 4.34.1 conformance trace fixture.

Stdlib only. Invokes `lean --run tests/conformance/emit_traces.lean` against
the compiled `.lake/build/lib/lean` oleans for `KillSwitchExhibit` and
`CostGovernorExhibit` and binds exact SHA-256 hashes of the source exhibits.

Usage:
  python tests/conformance/generate_fixture.py --write
  python tests/conformance/generate_fixture.py --check
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EMIT_LEAN = ROOT / "tests" / "conformance" / "emit_traces.lean"
FIXTURE_PATH = (
    ROOT / "tests" / "conformance" / "fixtures" / "kill_switch_cost_governor_traces.json"
)
EXHIBIT_IMPORT_RE = re.compile(r"^import HummblFormalization\.(\w+)$", re.M)
LEAN_BUILD_LIB = ROOT / ".lake" / "build" / "lib" / "lean"

EXHIBIT_PATHS = (
    "HummblFormalization/KillSwitchExhibit.lean",
    "HummblFormalization/CostGovernorExhibit.lean",
)

EPISTEMIC_SCOPE = (
    "Deterministic reference traces generated directly by executing Lean 4.34.1 "
    "over the admitted KillSwitchExhibit and CostGovernorExhibit definitions. "
    "Passing downstream runtime conformance tests establishes agreement on tested "
    "cases, not proof of runtime equivalence. Spec-to-runtime deltas listed below "
    "were identified by manual comparison."
)

MANUAL_COMPARISON_DELTAS = [
    {
        "id": "kill_switch_tier_granularity",
        "module": "KillSwitchExhibit vs hummbl_governance.KillSwitch",
        "summary": (
            "KillSwitchExhibit models three action tiers (safetyCritical, readOnly, mutating) "
            "and allows readOnly in haltNoncritical. Python KillSwitch models two tiers "
            "(critical_tasks vs non-critical, matching oss GovernanceStateMachines.taskAllowed) "
            "and denies non-critical tasks in HALT_NONCRITICAL; disengage() also releases only "
            "to DISENGAGED rather than an arbitrary target mode. SafetyLatch/HMAC/persistence "
            "coupling is modeled in oss GovernanceStateMachines.lean."
        ),
    },
    {
        "id": "cost_governor_prespend_admission",
        "module": "CostGovernorExhibit vs hummbl_governance.CostGovernor",
        "summary": (
            "CostGovernorExhibit enforces a pre-spend admission gate (spent + cost <= budget) "
            "that rejects over-cap requests without mutating spent. Python CostGovernor "
            "currently records usage post-hoc via record_usage() without rejecting over-cap "
            "spend before committing. Tested as a strict xfail in oss until a separate "
            "try_admit_spend design (whole-number units, DB-level locking, reserve-then-settle, "
            "and callers) is reviewed and implemented."
        ),
    },
    {
        "id": "cost_governor_decimal_vs_nat",
        "module": "CostGovernorExhibit vs hummbl_governance.CostGovernor",
        "summary": (
            "CostGovernorExhibit operates on exact whole-number Nat units. Python CostGovernor "
            "stores floating-point currency values in SQLite REAL columns (subject to IEEE-754 "
            "representation error such as 0.1 + 0.2 != 0.3)."
        ),
    },
    {
        "id": "cost_governor_daily_utc_reset",
        "module": "CostGovernorExhibit vs hummbl_governance.CostGovernor",
        "summary": (
            "CostGovernorExhibit models a single non-resetting cumulative spent accumulator. "
            "Python CostGovernor aggregates spend per UTC calendar day via "
            "get_daily_spend(target_date), resetting daily totals across UTC midnight."
        ),
    },
    {
        "id": "circuit_breaker_single_probe_mutex",
        "module": "CircuitBreakerExhibit vs hummbl_governance.CircuitBreaker",
        "summary": (
            "Python CircuitBreaker enforces a HALF_OPEN single-probe mutex "
            "(_half_open_probe_in_flight, modeled in oss GovernanceStateMachines.cbAdmits) "
            "and wall-clock monotonic recovery_timeout, whereas CircuitBreakerExhibit models "
            "discrete cooldown ticks without an in-flight probe mutex."
        ),
    },
    {
        "id": "lamport_clock_max_delta_guard",
        "module": "CausalClockExhibit vs hummbl_governance.LamportClock",
        "summary": (
            "Python LamportClock enforces a max_delta forward-jump DoS guard on receive(), "
            "intentionally diverging from CausalClockExhibit.lamportReceive_gt_remote when "
            "remote > local + max_delta."
        ),
    },
    {
        "id": "capability_fence_empty_default",
        "module": "CapabilityLatticeExhibit vs hummbl_governance.CapabilityFence",
        "summary": (
            "Bare CapabilityFence() defaults to allow_all_if_empty=True for backward "
            "compatibility, whereas CapabilityLatticeExhibit.emptyCap is default-deny "
            "(matched by allow_all_if_empty=False and from_delegation_token)."
        ),
    },
]


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_lean_emitter(emitter: Path = EMIT_LEAN) -> dict:
    """Run the emitter against its exhibits, compiled now from their current source.

    An earlier build is not used: Lean loads a compiled module without checking that it
    matches its source, so an edited exhibit would be recorded with its old traces.
    """
    lean_bin = os.environ.get("LEAN") or shutil.which("lean")
    if not lean_bin:
        raise FileNotFoundError("lean binary not found on PATH")
    with tempfile.TemporaryDirectory() as folder:
        env = dict(os.environ, LEAN_PATH=folder)
        for name in EXHIBIT_IMPORT_RE.findall(emitter.read_text(encoding="utf-8")):
            compiled = Path(folder, "HummblFormalization", f"{name}.olean")
            compiled.parent.mkdir(exist_ok=True)
            source = ROOT / "HummblFormalization" / f"{name}.lean"
            run_lean([lean_bin, "-o", str(compiled), str(source)], env)
        return json.loads(run_lean([lean_bin, "--run", str(emitter)], env))


def run_lean(command: list[str], env: dict) -> str:
    proc = subprocess.run(
        command, cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8", timeout=300
    )
    if proc.returncode != 0:
        raise RuntimeError(f"{command} exited {proc.returncode}:\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def build_fixture() -> dict:
    emitted = run_lean_emitter()
    return {
        "schema": "hummbl.lean-conformance-traces.v0.1",
        "reference_repo": "hummbl-io/hummbl-formalization",
        "lean_toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "emitter": emitted["emitter"],
        "modules": emitted["modules"],
        "module_sha256": {
            rel: file_sha256(ROOT / rel) for rel in EXHIBIT_PATHS
        },
        "epistemic_scope": EPISTEMIC_SCOPE,
        "manual_comparison_deltas": MANUAL_COMPARISON_DELTAS,
        "kill_switch": emitted["kill_switch"],
        "cost_governor": emitted["cost_governor"],
    }


def render_fixture(payload: dict) -> str:
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate or check Lean conformance trace fixture.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="write fixture JSON from live Lean")
    mode.add_argument("--check", action="store_true", help="verify checked-in fixture matches live Lean")
    args = parser.parse_args(argv)

    rendered = render_fixture(build_fixture())
    if args.write:
        FIXTURE_PATH.parent.mkdir(parents=True, exist_ok=True)
        FIXTURE_PATH.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"WROTE {FIXTURE_PATH.relative_to(ROOT).as_posix()} ({len(rendered)} bytes)")
        return 0

    if not FIXTURE_PATH.is_file():
        print(f"MISSING fixture: {FIXTURE_PATH}", file=sys.stderr)
        return 1
    actual = FIXTURE_PATH.read_text(encoding="utf-8")
    if actual != rendered:
        print(f"DRIFT detected in {FIXTURE_PATH}; rerun with --write", file=sys.stderr)
        return 1
    print(f"CONFORMANCE FIXTURE OK: {FIXTURE_PATH.relative_to(ROOT).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
