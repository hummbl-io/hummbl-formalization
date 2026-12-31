#!/usr/bin/env python3
"""Admit modules against frozen manifests. Stdlib only. No network.

Stages per manifest:
  1. forbidden-token scan (sorry/axiom/partial/unsafe/sorryAx/native_decide)
  2. frozen statement identity (exact text + sha256)
  3. negative tests (altered claim, stale hash, planted sorry are rejected)
  4. bibliography_claim_id allocation against research/claims-index.json
  5. axiom manifest: `#print axioms` per frozen statement via `lake env lean`,
     compared against the recorded `axioms` field. Skipped with
     --static-only, when the module is not built in this environment, or for
     Base120 stubs. A manifest cannot opt out.

`--write-axioms` populates the `axioms` fields from a live kernel report,
then re-verifies them in the same run.

Base120 family files under HummblFormalization/Base120_*.lean are discovered
from research/base120-*/admitted.json (main #42/#43). Those manifests stay
on main; this successor does not delete them.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

if __package__:
    from . import statement_identity
else:
    import statement_identity

ROOT = Path(__file__).resolve().parents[2]
CLAIMS_INDEX = ROOT / "research" / "claims-index.json"
# Declaration keywords tolerate leading modifiers/attributes (private axiom,
# @[simp] unsafe def). `sorry`/`admit`/`sorryAx`/`native_decide` are banned
# as bare tokens in code; comments are masked.
FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|\bsorryAx\b|\bnative_decide\b"
    r"|^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|meta)\s+)*"
    r"(?:axiom|partial|unsafe)\b",
    re.MULTILINE,
)
FORBIDDEN_AXIOMS = {"sorryAx"}
SCHEMA = "seed-lab.admitted.v0.2"
# Every Base120 family file is a stub: it must say so in its header, so a
# doctrine-named module cannot be cited as a formalization of that doctrine.
BASE120_SCOPE_MARKER = "Scope: stub. Proves only that the two constructors are distinct"

CORE_MANIFESTS = [
    {
        "lean": ROOT / "HummblFormalization" / "HamletCommissionExhibit.lean",
        "admitted": ROOT / "research" / "hamlet-commission" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/HamletCommissionExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "ReceiptIntegrityExhibit.lean",
        "admitted": ROOT / "research" / "receipt-integrity-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/ReceiptIntegrityExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "DoctrineAmendmentExhibit.lean",
        "admitted": ROOT / "research" / "doctrine-amendment-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/DoctrineAmendmentExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "RollbackRecoveryExhibit.lean",
        "admitted": ROOT / "research" / "rollback-recovery-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/RollbackRecoveryExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "ContestabilityGateExhibit.lean",
        "admitted": ROOT / "research" / "contestability-gate-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/ContestabilityGateExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "TrustSweepExhibit.lean",
        "admitted": ROOT / "research" / "trust-sweep-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/TrustSweepExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CognitiveLedgerExhibit.lean",
        "admitted": ROOT / "research" / "cognitive-ledger-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CognitiveLedgerExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "QuorumConsensusExhibit.lean",
        "admitted": ROOT / "research" / "quorum-consensus-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/QuorumConsensusExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CausalClockExhibit.lean",
        "admitted": ROOT / "research" / "causal-clock-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CausalClockExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "FencingLeaseExhibit.lean",
        "admitted": ROOT / "research" / "fencing-lease-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/FencingLeaseExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "TaskDagExhibit.lean",
        "admitted": ROOT / "research" / "task-dag-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/TaskDagExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CircuitBreakerExhibit.lean",
        "admitted": ROOT / "research" / "circuit-breaker-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CircuitBreakerExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "RateLimiterExhibit.lean",
        "admitted": ROOT / "research" / "rate-limiter-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/RateLimiterExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "RetryBackoffExhibit.lean",
        "admitted": ROOT / "research" / "retry-backoff-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/RetryBackoffExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "EscalationPolicyExhibit.lean",
        "admitted": ROOT / "research" / "escalation-policy-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/EscalationPolicyExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CriticalLineExhibit.lean",
        "admitted": ROOT / "research" / "critical-line-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CriticalLineExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "SeedLab.lean",
        "admitted": ROOT / "research" / "seed-lab" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/SeedLab.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Transformations.lean",
        "admitted": ROOT / "research" / "transformations" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Transformations.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "FieldCarrier.lean",
        "admitted": ROOT / "research" / "field-carrier" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/FieldCarrier.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "AshbyWissnerGross.lean",
        "admitted": ROOT / "research" / "ashby-wg" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/AshbyWissnerGross.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "InversionExhibit.lean",
        "admitted": ROOT / "research" / "inversion-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/InversionExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "TenableTheory.lean",
        "admitted": ROOT / "research" / "tenable-theory" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/TenableTheory.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "TameSlice.lean",
        "admitted": ROOT / "research" / "tame-slice" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/TameSlice.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "EpistemicTierExhibit.lean",
        "admitted": ROOT / "research" / "epistemic-tier-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/EpistemicTierExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "ProvenanceLedger.lean",
        "admitted": ROOT / "research" / "provenance-ledger" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/ProvenanceLedger.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "AuditTrailExhibit.lean",
        "admitted": ROOT / "research" / "audit-trail-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/AuditTrailExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "MonotonePipelineExhibit.lean",
        "admitted": ROOT / "research" / "monotone-pipeline-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/MonotonePipelineExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "IdempotencyExhibit.lean",
        "admitted": ROOT / "research" / "idempotency-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/IdempotencyExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "WindowExhibit.lean",
        "admitted": ROOT / "research" / "window-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/WindowExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "PositionalNumeralExhibit.lean",
        "admitted": ROOT / "research" / "positional-numeral-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/PositionalNumeralExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "AshbyFiniteVariety.lean",
        "admitted": ROOT / "research" / "ashby-finite-variety" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/AshbyFiniteVariety.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "RecursionExhibit.lean",
        "admitted": ROOT / "research" / "recursion-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/RecursionExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120" / "PipelineAlgebra.lean",
        "admitted": ROOT / "research" / "pipeline-algebra" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Base120/PipelineAlgebra.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "PerspectiveExhibit.lean",
        "admitted": ROOT / "research" / "perspective-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/PerspectiveExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CompositionExhibit.lean",
        "admitted": ROOT / "research" / "composition-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CompositionExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "DecompositionExhibit.lean",
        "admitted": ROOT / "research" / "decomposition-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/DecompositionExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "SystemsExhibit.lean",
        "admitted": ROOT / "research" / "systems-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/SystemsExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "TransformationAlgebra.lean",
        "admitted": ROOT / "research" / "transformation-algebra" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/TransformationAlgebra.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "GovernanceGateExhibit.lean",
        "admitted": ROOT / "research" / "governance-gate-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/GovernanceGateExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "DelegationExhibit.lean",
        "admitted": ROOT / "research" / "delegation-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/DelegationExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CapabilityLatticeExhibit.lean",
        "admitted": ROOT / "research" / "capability-lattice-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CapabilityLatticeExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "KillSwitchExhibit.lean",
        "admitted": ROOT / "research" / "kill-switch-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/KillSwitchExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "CostGovernorExhibit.lean",
        "admitted": ROOT / "research" / "cost-governor-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/CostGovernorExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "ContractCompatExhibit.lean",
        "admitted": ROOT / "research" / "contract-compat-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/ContractCompatExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "GovernanceComposeExhibit.lean",
        "admitted": ROOT / "research" / "governance-compose-exhibit" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/GovernanceComposeExhibit.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120" / "Semantics" / "RE1.lean",
        "admitted": ROOT / "research" / "semantics-re1" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Base120/Semantics/RE1.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Tenable.lean",
        "admitted": ROOT / "research" / "tenable" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Tenable.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120" / "BondingRules.lean",
        "admitted": ROOT / "research" / "bonding-rules" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Base120/BondingRules.lean",
        "namespace": "HummblFormalization.Base120.Bonding",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Basic.lean",
        "admitted": ROOT / "research" / "basic" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Basic.lean",
        "namespace": "HummblFormalization.McShea",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120" / "Semantics" / "SY7.lean",
        "admitted": ROOT / "research" / "semantics-sy7" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Base120/Semantics/SY7.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120" / "Semantics" / "IN8.lean",
        "admitted": ROOT / "research" / "semantics-in8" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Base120/Semantics/IN8.lean",
    },
    {
        "lean": ROOT / "HummblFormalization" / "Base120" / "Semantics" / "P15.lean",
        "admitted": ROOT / "research" / "semantics-p15" / "admitted.json",
        "schema": SCHEMA,
        "module": "HummblFormalization/Base120/Semantics/P15.lean",
    },
]

SORRY_ONLY = [
    ROOT / "HummblFormalization" / "Base120.lean",
]

AXIOM_DEPENDS = re.compile(r"^'(.+)' depends on axioms: \[([^\]]*)\]\r?$", re.MULTILINE)
AXIOM_NONE = re.compile(r"^'(.+)' does not depend on any axioms\r?$", re.MULTILINE)


def fail(msg: str) -> int:
    print(f"ADMIT FAIL: {msg}", file=sys.stderr)
    return 1


def ns_of(module: str) -> str:
    return module.replace("/", ".").removesuffix(".lean")


def decl_ns_of(spec: dict) -> str:
    return spec.get("namespace") or ns_of(spec["module"])


def check_forbidden(src: str, name: str) -> list[str]:
    hits = []
    code = statement_identity.code_mask(src, hide_literals=False)
    for i, line in enumerate(code.splitlines(), 1):
        if FORBIDDEN.search(line):
            hits.append(f"{name} code-line {i}: {line.strip()}")
    return hits


def check_statements(module: str, declarations: dict[str, str], records: list[dict]) -> list[str]:
    errors = []
    for rec in records:
        text = rec["text"]
        if declarations.get(rec["name"]) != text:
            errors.append(f"missing statement {rec['id']}: {text!r}")
            continue
        digest = statement_identity.digest(module, rec["name"], text)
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


def check_manifest_fields(data: dict, adm: Path) -> str | None:
    """Fields that would let a manifest switch off its own audit."""
    if "axiom_inspection" in data:
        return (
            f"{adm}: axiom_inspection is no longer accepted; the axiom stage "
            "cannot be switched off by the manifest"
        )
    return None


def negative_tests(src: str, module: str, declarations: dict[str, str], records: list[dict]) -> list[str]:
    errors = []
    bogus = dict(records[0])
    bogus["text"] = "theorem altered_claim : False := by sorry"
    bogus["sha256"] = statement_identity.digest(module, bogus["name"], bogus["text"])
    if not check_statements(module, declarations, [bogus]):
        errors.append("altered claim was not rejected")
    stale = dict(records[0])
    stale["sha256"] = "0" * 64
    if not check_statements(module, declarations, [stale]):
        errors.append("stale hash was not rejected")
    for planted in (
        "theorem planted_sorry : True := by sorry",
        "theorem planted_term : True := sorry",
        "theorem planted_exact : True := by exact sorry",
        "private axiom planted_axiom : True",
        "@[simp] unsafe def planted_unsafe : Nat := 0",
    ):
        if not check_forbidden(src + "\n" + planted + "\n", "poison"):
            errors.append(f"planted form was not rejected: {planted!r}")
    if not check_manifest_fields({"axiom_inspection": "not_run"}, Path("poison.json")):
        errors.append("axiom_inspection opt-out was not rejected")
    return errors


def discover_base120() -> tuple[list[dict], str | None]:
    """Pair each Base120_*.lean with research/base120-*/admitted.json."""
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

    aggregator = ROOT / "HummblFormalization" / "Base120.lean"
    imported = {
        "HummblFormalization/" + line.split()[1].split(".", 1)[1] + ".lean"
        for line in aggregator.read_text(encoding="utf-8").splitlines()
        if line.startswith("import HummblFormalization.Base120_")
    }
    not_imported = sorted(lean_modules - imported)
    if not_imported:
        return [], "not imported by Base120.lean: " + ", ".join(not_imported)
    for spec in specs:
        text = spec["lean"].read_text(encoding="utf-8")
        if BASE120_SCOPE_MARKER not in text:
            return [], (
                f"{spec['module']}: missing scope marker "
                f"{BASE120_SCOPE_MARKER!r} in the header"
            )
    return specs, None


def load_manifests() -> tuple[list[dict], str | None]:
    base120, err = discover_base120()
    if err:
        return [], err
    return CORE_MANIFESTS + base120, None


def module_importable(module: str) -> bool:
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT,
        input=f"import {ns_of(module)}\n", capture_output=True,
        encoding="utf-8", errors="replace", timeout=300,
    )
    return proc.returncode == 0


def collect_axioms(
    module: str, names: list[str], *, decl_ns: str | None = None
) -> dict[str, list[str]] | str:
    import_ns = ns_of(module)
    target_ns = decl_ns or import_ns
    commands = [f"import {import_ns}", *(f"#print axioms {target_ns}.{name}" for name in names)]
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT,
        input="\n".join(commands) + "\n", capture_output=True,
        encoding="utf-8", errors="replace", timeout=900,
    )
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
    missing = [f"{target_ns}.{n}" for n in names if f"{target_ns}.{n}" not in result]
    if missing:
        return f"no axiom verdict for: {', '.join(missing)}\nraw output: {out.strip()[:800]}"
    return result


def check_axioms(spec: dict, records: list[dict], verdicts: dict[str, list[str]]) -> list[str]:
    ns = decl_ns_of(spec)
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
    core = {ns_of(spec["module"]) for spec in CORE_MANIFESTS}
    ap.add_argument("--require-module", action="append", choices=sorted(core), default=[],
                    help="require live axiom verdicts for this module (repeatable)")
    ap.add_argument("--require-all-core", action="store_true",
                    help="require live axiom verdicts for every core manifest")
    args = ap.parse_args()
    required = core if args.require_all_core else set(args.require_module)
    if args.static_only and (required or args.write_axioms):
        ap.error("--static-only cannot verify or write live axioms")

    if not args.static_only and shutil.which("lake") is None:
        return fail(
            "lake not on PATH; axiom stage cannot run "
            "(use --static-only for textual checks)"
        )

    if not CLAIMS_INDEX.is_file():
        return fail(f"missing {CLAIMS_INDEX}")
    claims = json.loads(CLAIMS_INDEX.read_text(encoding="utf-8")).get("claims", {})

    manifests, err = load_manifests()
    if err:
        return fail(err)

    n_stmt = 0
    n_base120 = 0
    n_axiom_ok = 0
    n_axiom_skipped = 0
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
        target_ns = decl_ns_of(spec)
        manifest_ns = data.get("namespace")
        if "namespace" in spec:
            if manifest_ns != target_ns:
                return fail(
                    f"namespace mismatch in {adm}: got {manifest_ns!r}, expected {target_ns!r}"
                )
        elif manifest_ns is not None and manifest_ns != target_ns:
            return fail(
                f"unexpected namespace in {adm}: got {manifest_ns!r}, expected {target_ns!r}"
            )
        field_err = check_manifest_fields(data, adm)
        if field_err:
            return fail(field_err)
        if data.get("statement_identity") != statement_identity.VERSION:
            return fail(f"unexpected statement identity version in {adm}")
        try:
            declarations = statement_identity.declarations(
                src,
                spec["module"],
                namespace=spec.get("namespace"),
            )
            hits = check_forbidden(src, lean.name)
        except ValueError as exc:
            return fail(f"{lean}: {exc}")
        if hits:
            return fail("forbidden token:\n  " + "\n  ".join(hits))
        recs = data.get("statements") or []
        if not recs:
            return fail(f"no frozen statements in {adm}")
        errs = check_statements(spec["module"], declarations, recs)
        if errs:
            return fail("\n  ".join(errs))
        errs = check_claim_ids(recs, claims)
        if errs:
            return fail("claims index:\n  " + "\n  ".join(errs))
        neg = negative_tests(src, spec["module"], declarations, recs)
        if neg:
            return fail("negative tests:\n  " + "\n  ".join(neg))
        if args.static_only:
            n_stmt += len(recs)
            if spec["module"].startswith("HummblFormalization/Base120_"):
                n_base120 += 1
            continue
        if spec["module"].startswith("HummblFormalization/Base120_"):
            # Stub "is_defined" theorems. Main never ran #print axioms on them;
            # declaration names in admitted.json do not match kernel constants.
            print(f"AXIOM SKIP: {spec['module']} Base120 stub (textual only)")
            n_stmt += len(recs)
            n_base120 += 1
            n_axiom_skipped += len(recs)
            continue
        ns = ns_of(spec["module"])
        if ns not in required and not module_importable(spec["module"]):
            print(f"AXIOM SKIP: {spec['module']} not built in this environment")
            n_stmt += len(recs)
            n_axiom_skipped += len(recs)
            continue
        verdicts = collect_axioms(
            spec["module"],
            [r["name"] for r in recs],
            decl_ns=target_ns,
        )
        if isinstance(verdicts, str):
            return fail(verdicts)
        if args.write_axioms:
            for rec in recs:
                rec["axioms"] = verdicts[f"{target_ns}.{rec['name']}"]
        errs = check_axioms(spec, recs, verdicts)
        if errs:
            return fail("axiom manifest:\n  " + "\n  ".join(errs))
        if args.write_axioms:
            write_manifest(adm, data)
        n_stmt += len(recs)
        n_axiom_ok += len(recs)
    for path in SORRY_ONLY:
        if not path.is_file():
            return fail(f"missing {path}")
        hits = check_forbidden(path.read_text(encoding="utf-8"), path.name)
        if hits:
            return fail("forbidden token:\n  " + "\n  ".join(hits))
    if not args.static_only and not n_axiom_ok:
        return fail("no live axiom verdicts; use --static-only for a textual check")
    if args.static_only:
        axiom_note = "axioms not run (--static-only)"
    else:
        axiom_note = f"axioms: {n_axiom_ok} verified, {n_axiom_skipped} skipped"
    print(
        f"ADMIT OK: {n_stmt} frozen statements "
        f"({n_base120} Base120 modules), modules clean ({axiom_note})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
