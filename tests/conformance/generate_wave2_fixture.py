#!/usr/bin/env python3
"""Generate or verify the Wave 2 Lean 4.34.1 conformance trace fixture.

Stdlib only. Compiles and runs `tests/conformance/emit_wave2_traces.lean`
against the current source of `DelegationExhibit`, `CapabilityLatticeExhibit`,
and `GovernanceGateExhibit`, binding exact SHA-256 hashes of those modules.

Usage:
  python tests/conformance/generate_wave2_fixture.py --write
  python tests/conformance/generate_wave2_fixture.py --check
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
EMIT_LEAN = ROOT / "tests" / "conformance" / "emit_wave2_traces.lean"
FIXTURE_PATH = (
    ROOT / "tests" / "conformance" / "fixtures" / "wave2_governance_traces.json"
)
EXHIBIT_IMPORT_RE = re.compile(r"^import HummblFormalization\.(\w+)$", re.M)
LEAN_BUILD_LIB = ROOT / ".lake" / "build" / "lib" / "lean"

EXHIBIT_PATHS = (
    "HummblFormalization/DelegationExhibit.lean",
    "HummblFormalization/CapabilityLatticeExhibit.lean",
    "HummblFormalization/GovernanceGateExhibit.lean",
)

EPISTEMIC_SCOPE = (
    "Deterministic reference traces generated directly by executing Lean 4.34.1 "
    "over the admitted DelegationExhibit, CapabilityLatticeExhibit, and "
    "GovernanceGateExhibit definitions. Passing downstream runtime conformance "
    "tests establishes agreement on tested cases, not proof of runtime "
    "equivalence. Spec-to-runtime deltas listed below were identified by "
    "manual comparison."
)

MANUAL_COMPARISON_DELTAS = [
    {
        "id": "delegation_crypto_and_expiry_external",
        "module": "DelegationExhibit vs hummbl_governance.delegation",
        "summary": (
            "DelegationExhibit evaluates scope intersection, revocation flags, and "
            "killSwitch dominance over abstract Scope functions, leaving HMAC/Ed25519 "
            "signature verification, wall-clock TTL expiry, and grantor-to-grantee "
            "chain connectedness as external preconditions."
        ),
    },
    {
        "id": "capability_fence_empty_default",
        "module": "CapabilityLatticeExhibit vs hummbl_governance.CapabilityFence",
        "summary": (
            "CapabilityLatticeExhibit.emptyCap is strictly default-deny, whereas bare "
            "Python CapabilityFence() defaults to allow_all_if_empty=True for backward "
            "compatibility (default-deny requires allow_all_if_empty=False or "
            "from_delegation_token())."
        ),
    },
    {
        "id": "governance_gate_supersession_and_signing",
        "module": "GovernanceGateExhibit vs agents:scripts/check_bus_review_gate.py",
        "summary": (
            "GovernanceGateExhibit models permanent per-head blocking signals "
            "(veto/changes/hold), exact-head binding, seat deduplication, and "
            "cross-lineage accepts. The fleet Python gate additionally supports "
            "per-reviewer verdict supersession on the same head, Ed25519 signature "
            "verification, UNVERIFIED disclosed-reviewer exceptions, and "
            "unknown-author disjoint-pair fallback."
        ),
    },
]


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _resolve_lean_bin() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean:
        return env_lean
    found = shutil.which("lean")
    if not found:
        raise FileNotFoundError("lean binary not found on PATH")
    # On Windows, elan dispatches on argv[0] case-sensitively and rejects
    # uppercase .EXE returned by shutil.which; invoking bare "lean" works.
    return "lean" if os.name == "nt" else found


def run_lean(command: list[str], env: dict) -> str:
    proc = subprocess.run(
        command,
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=300,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"{command} exited {proc.returncode}:\n{proc.stdout}\n{proc.stderr}"
        )
    return proc.stdout


def run_lean_emitter(emitter: Path = EMIT_LEAN) -> dict:
    """Compile the target exhibits from current source and execute the emitter."""
    lean_bin = _resolve_lean_bin()
    with tempfile.TemporaryDirectory() as folder:
        env = dict(os.environ, LEAN_PATH=folder)
        for name in EXHIBIT_IMPORT_RE.findall(emitter.read_text(encoding="utf-8")):
            compiled = Path(folder, "HummblFormalization", f"{name}.olean")
            compiled.parent.mkdir(exist_ok=True)
            source = ROOT / "HummblFormalization" / f"{name}.lean"
            run_lean([lean_bin, "-o", str(compiled), str(source)], env)
        return json.loads(run_lean([lean_bin, "--run", str(emitter)], env))


def build_fixture() -> dict:
    emitted = run_lean_emitter()
    return {
        "schema": "hummbl.lean-conformance-traces.v0.1",
        "reference_repo": "hummbl-io/hummbl-formalization",
        "lean_toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "emitter": emitted["emitter"],
        "modules": emitted["modules"],
        "module_sha256": {rel: file_sha256(ROOT / rel) for rel in EXHIBIT_PATHS},
        "epistemic_scope": EPISTEMIC_SCOPE,
        "manual_comparison_deltas": MANUAL_COMPARISON_DELTAS,
        "delegation": emitted["delegation"],
        "capability_lattice": emitted["capability_lattice"],
        "governance_gate": emitted["governance_gate"],
    }


def render_fixture(payload: dict) -> str:
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate or check Wave 2 Lean conformance trace fixture."
    )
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
    print(f"CONFORMANCE WAVE 2 FIXTURE OK: {FIXTURE_PATH.relative_to(ROOT).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
