import json
import os
import shutil
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "seed_lab"))
sys.path.insert(0, str(ROOT / "tests" / "conformance"))
import admit  # noqa: E402
import generate_wave2_fixture as gen  # noqa: E402

EMIT_LEAN = gen.EMIT_LEAN
FIXTURE_PATH = gen.FIXTURE_PATH
LEAN_BUILD_LIB = gen.LEAN_BUILD_LIB
ACTIONS = ("read", "edit", "merge", "forcePush")


def _olean_path(module: str) -> Path:
    return LEAN_BUILD_LIB / Path(*module.split(".")).with_suffix(".olean")


class Wave2ConformanceTraceFixtureTests(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))

    def test_emitter_has_no_forbidden_tokens(self):
        src = EMIT_LEAN.read_text(encoding="utf-8")
        self.assertEqual(
            admit.check_forbidden(src, EMIT_LEAN.relative_to(ROOT).as_posix()),
            [],
        )

    def test_fixture_schema_provenance_and_delta_catalog(self):
        self.assertEqual(self.fixture["schema"], "hummbl.lean-conformance-traces.v0.1")
        self.assertEqual(self.fixture["reference_repo"], "hummbl-io/hummbl-formalization")
        expected_tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        self.assertEqual(self.fixture["lean_toolchain"], expected_tc)
        self.assertEqual(
            self.fixture["modules"],
            [
                "HummblFormalization.DelegationExhibit",
                "HummblFormalization.CapabilityLatticeExhibit",
                "HummblFormalization.GovernanceGateExhibit",
            ],
        )
        sha_map = self.fixture["module_sha256"]
        self.assertEqual(set(sha_map.keys()), set(gen.EXHIBIT_PATHS))
        for rel_path, expected_sha in sha_map.items():
            self.assertEqual(
                gen.file_sha256(ROOT / rel_path),
                expected_sha,
                f"module_sha256 drift for {rel_path}; regenerate fixture from Lean",
            )
        scope = self.fixture["epistemic_scope"].lower()
        self.assertIn("agreement on tested cases", scope)
        self.assertIn("manual comparison", scope)
        delta_ids = {entry["id"] for entry in self.fixture["manual_comparison_deltas"]}
        for required_id in (
            "delegation_crypto_and_expiry_external",
            "capability_fence_empty_default",
            "governance_gate_supersession_and_signing",
        ):
            self.assertIn(required_id, delta_ids)

    def test_delegation_fixture_invariants(self):
        cases = self.fixture["delegation"]["cases"]
        self.assertGreaterEqual(len(cases), 5)
        for case in cases:
            root = case["root_scope"]
            auth = case["authorized"]
            self.assertEqual(set(auth.keys()), set(ACTIONS))
            if case["kill_switch"]:
                self.assertTrue(all(not v for v in auth.values()))
            any_revoked = any(link["revoked"] for link in case["chain"])
            if any_revoked:
                self.assertTrue(all(not v for v in auth.values()))
            for act in ACTIONS:
                if auth[act]:
                    self.assertFalse(case["kill_switch"])
                    self.assertTrue(root[act])
                    for link in case["chain"]:
                        self.assertFalse(link["revoked"])
                        self.assertTrue(link["requested"][act])
            # Verify depth validity matches strict decrease from root_depth.
            d = case["root_depth"]
            expected_valid = True
            for link in case["chain"]:
                if not (link["depth"] < d):
                    expected_valid = False
                    break
                d = link["depth"]
            self.assertEqual(case["valid_depth"], expected_valid)

    def test_capability_lattice_fixture_invariants(self):
        cap_section = self.fixture["capability_lattice"]
        universe = [str(c) for c in cap_section["universe"]]
        traces = cap_section["traces"]
        self.assertGreaterEqual(len(traces), 4)
        for trace in traces:
            cur = set(trace["initial"])
            for c in universe:
                self.assertEqual(trace["initial_has_cap"][c], int(c) in cur)
            for step in trace["steps"]:
                op = step["op"]
                kind = op["kind"]
                if kind == "inter":
                    cur = cur & set(op["mask"])
                elif kind == "union":
                    cur = cur | set(op["extra"])
                elif kind == "revoke":
                    cur.discard(op["cap"])
                elif kind == "safeGrant":
                    a, b, tgt = op["sod_a"], op["sod_b"], op["target"]
                    if tgt == a:
                        if b not in cur and a != b:
                            cur.add(tgt)
                    elif tgt == b:
                        if a not in cur:
                            cur.add(tgt)
                    else:
                        cur.add(tgt)
                    # Separation of duties preserved when starting clean.
                    self.assertFalse(a in cur and b in cur)
                else:
                    self.fail(f"unexpected op kind {kind!r}")
                for c in universe:
                    self.assertEqual(step["has_cap"][c], int(c) in cur)
            self.assertEqual(trace["final_has_cap"], trace["steps"][-1]["has_cap"])

    def test_governance_gate_fixture_invariants(self):
        cases = self.fixture["governance_gate"]["cases"]
        self.assertGreaterEqual(len(cases), 6)
        for case in cases:
            head = case["head"]
            quorum = case["min_quorum"]
            log = case["log"]
            expected_valid = [
                r["head"] == head
                and r["verdict"] == "adopt"
                and r["reviewer_seat"] != r["author_seat"]
                and r["reviewer_lineage"] != r["author_lineage"]
                for r in log
            ]
            self.assertEqual(case["per_receipt_valid_accept"], expected_valid)
            seen_seats = {
                r["reviewer_seat"]
                for r, ok in zip(log, expected_valid)
                if ok
            }
            self.assertEqual(set(case["accept_seats"]), seen_seats)
            self.assertEqual(len(case["accept_seats"]), len(seen_seats))
            self.assertEqual(case["accept_count"], len(seen_seats))
            expected_blocking = any(
                r["head"] == head and r["verdict"] in ("veto", "changes", "hold")
                for r in log
            )
            self.assertEqual(case["has_blocking"], expected_blocking)
            self.assertEqual(
                case["merge_authorized"],
                (not expected_blocking) and len(seen_seats) >= quorum,
            )

    def test_live_lean_emitter_matches_checked_in_fixture(self):
        required_oleans = [
            _olean_path("HummblFormalization.DelegationExhibit"),
            _olean_path("HummblFormalization.CapabilityLatticeExhibit"),
            _olean_path("HummblFormalization.GovernanceGateExhibit"),
        ]
        lean_bin = os.environ.get("LEAN") or shutil.which("lean")
        in_ci = os.environ.get("CI", "").lower() in ("1", "true", "yes")
        if not lean_bin or not all(p.is_file() for p in required_oleans):
            if in_ci:
                self.fail(
                    f"CI requires live Lean Wave 2 trace verification (lean={lean_bin!r}, "
                    f"oleans={[str(p) for p in required_oleans]})"
                )
            self.skipTest(
                "compiled Delegation/CapabilityLattice/GovernanceGate oleans or lean absent locally"
            )

        expected_text = gen.render_fixture(gen.build_fixture())
        actual_text = FIXTURE_PATH.read_text(encoding="utf-8")
        self.assertEqual(
            actual_text,
            expected_text,
            "checked-in Wave 2 conformance fixture drifted from live Lean emitter; "
            "run `python tests/conformance/generate_wave2_fixture.py --write`",
        )


if __name__ == "__main__":
    unittest.main()
