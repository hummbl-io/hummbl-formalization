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
import generate_fixture  # noqa: E402

EMIT_LEAN = generate_fixture.EMIT_LEAN
FIXTURE_PATH = generate_fixture.FIXTURE_PATH
LEAN_BUILD_LIB = generate_fixture.LEAN_BUILD_LIB

MODE_RANK = {
    "normal": 0,
    "haltNoncritical": 1,
    "haltAll": 2,
    "emergency": 3,
}
ACTION_TIERS = ("safetyCritical", "readOnly", "mutating")


def _olean_path(module: str) -> Path:
    return LEAN_BUILD_LIB / Path(*module.split(".")).with_suffix(".olean")


class ConformanceTraceFixtureTests(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))

    def test_emitter_has_no_forbidden_tokens(self):
        src = EMIT_LEAN.read_text(encoding="utf-8")
        self.assertEqual(admit.check_forbidden(src, EMIT_LEAN.relative_to(ROOT).as_posix()), [])

    def test_fixture_schema_provenance_and_delta_catalog(self):
        self.assertEqual(self.fixture["schema"], "hummbl.lean-conformance-traces.v0.1")
        self.assertEqual(self.fixture["reference_repo"], "hummbl-io/hummbl-formalization")
        expected_tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        self.assertEqual(self.fixture["lean_toolchain"], expected_tc)
        self.assertEqual(
            self.fixture["modules"],
            [
                "HummblFormalization.KillSwitchExhibit",
                "HummblFormalization.CostGovernorExhibit",
            ],
        )
        # Verify exact SHA-256 bindings to the frozen Lean exhibit files on disk.
        sha_map = self.fixture["module_sha256"]
        self.assertEqual(
            set(sha_map.keys()),
            {
                "HummblFormalization/KillSwitchExhibit.lean",
                "HummblFormalization/CostGovernorExhibit.lean",
            },
        )
        for rel_path, expected_sha in sha_map.items():
            self.assertEqual(
                generate_fixture.file_sha256(ROOT / rel_path),
                expected_sha,
                f"module_sha256 drift for {rel_path}; regenerate fixture from Lean",
            )
        # Verify epistemic honesty metadata (manual comparison + tested-case agreement).
        scope = self.fixture["epistemic_scope"].lower()
        self.assertIn("agreement on tested cases", scope)
        self.assertIn("manual comparison", scope)
        deltas = self.fixture["manual_comparison_deltas"]
        delta_ids = {entry["id"] for entry in deltas}
        for required_id in (
            "kill_switch_tier_granularity",
            "cost_governor_prespend_admission",
            "cost_governor_decimal_vs_nat",
            "cost_governor_daily_utc_reset",
            "circuit_breaker_single_probe_mutex",
        ):
            self.assertIn(required_id, delta_ids)

    def test_kill_switch_fixture_invariants(self):
        ks = self.fixture["kill_switch"]
        matrix = ks["mode_action_matrix"]
        self.assertEqual(set(matrix.keys()), set(MODE_RANK.keys()))
        for tier in ACTION_TIERS:
            self.assertTrue(matrix["normal"][tier])
            self.assertFalse(matrix["emergency"][tier])
        # Antitonicity: stricter mode never grants what a weaker mode denied.
        for m1, r1 in MODE_RANK.items():
            for m2, r2 in MODE_RANK.items():
                if r1 <= r2:
                    for tier in ACTION_TIERS:
                        if matrix[m2][tier]:
                            self.assertTrue(matrix[m1][tier])

        traces = ks["traces"]
        self.assertGreaterEqual(len(traces), 6)
        for trace in traces:
            steps = trace["steps"]
            self.assertTrue(steps)
            cur = trace["initial_mode"]
            for step in steps:
                nxt = step["mode_after"]
                self.assertIn(nxt, MODE_RANK)
                self.assertEqual(step["action_allowed"], matrix[nxt])
                if not trace["has_dual_auth_disengage"]:
                    self.assertGreaterEqual(MODE_RANK[nxt], MODE_RANK[cur])
                cur = nxt
            self.assertEqual(cur, trace["final_mode"])
            if trace["initial_mode"] == "emergency" and not trace["has_dual_auth_disengage"]:
                self.assertEqual(trace["final_mode"], "emergency")

    def test_cost_governor_fixture_invariants(self):
        traces = self.fixture["cost_governor"]["traces"]
        self.assertGreaterEqual(len(traces), 7)
        for trace in traces:
            budget = trace["budget"]
            steps = trace["steps"]
            self.assertTrue(steps)
            prev_spent = 0
            acc_sum = 0
            for idx, step in enumerate(steps, start=1):
                st = step["state_after"]
                cost = step["cost"]
                self.assertEqual(st["budget"], budget)
                self.assertLessEqual(st["spent"], budget)
                self.assertEqual(st["spent"] + st["remaining"], budget)
                self.assertGreaterEqual(st["spent"], prev_spent)
                self.assertEqual(st["accepted_count"] + st["rejected_count"], idx)
                if step["decision"] == "accepted":
                    self.assertLessEqual(prev_spent + cost, budget)
                    self.assertEqual(st["spent"], prev_spent + cost)
                    acc_sum += cost
                else:
                    self.assertEqual(step["decision"], "rejected")
                    self.assertGreater(prev_spent + cost, budget)
                    self.assertEqual(st["spent"], prev_spent)
                prev_spent = st["spent"]
            self.assertEqual(trace["final_state"], steps[-1]["state_after"])
            self.assertEqual(trace["accepted_cost"], acc_sum)
            self.assertEqual(trace["final_state"]["spent"], acc_sum)

    def test_live_lean_emitter_matches_checked_in_fixture(self):
        required_oleans = [
            _olean_path("HummblFormalization.KillSwitchExhibit"),
            _olean_path("HummblFormalization.CostGovernorExhibit"),
        ]
        lean_bin = os.environ.get("LEAN") or shutil.which("lean")
        in_ci = os.environ.get("CI", "").lower() in ("1", "true", "yes")
        if not lean_bin or not all(p.is_file() for p in required_oleans):
            if in_ci:
                self.fail(
                    f"CI requires live Lean trace verification (lean={lean_bin!r}, "
                    f"oleans={[str(p) for p in required_oleans]})"
                )
            self.skipTest("compiled KillSwitchExhibit/CostGovernorExhibit oleans or lean absent locally")

        expected_text = generate_fixture.render_fixture(generate_fixture.build_fixture())
        actual_text = FIXTURE_PATH.read_text(encoding="utf-8")
        self.assertEqual(
            actual_text,
            expected_text,
            "checked-in conformance fixture drifted from live Lean emitter; "
            "run `python tests/conformance/generate_fixture.py --write`",
        )


if __name__ == "__main__":
    unittest.main()
