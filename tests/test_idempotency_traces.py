import itertools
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
import generate_fixture as common  # noqa: E402
import generate_idempotency_fixture as gen  # noqa: E402


class IdempotencyTraceTests(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads(gen.FIXTURE_PATH.read_text(encoding="utf-8"))

    def test_emitter_has_no_forbidden_tokens(self):
        src = gen.EMIT_LEAN.read_text(encoding="utf-8")
        self.assertEqual(admit.check_forbidden(src, gen.EMIT_LEAN.name), [])

    def test_fixture_names_the_exact_model_it_came_from(self):
        self.assertEqual(self.fixture["module_sha256"], {gen.EXHIBIT: common.file_sha256(ROOT / gen.EXHIBIT)})
        self.assertEqual(
            self.fixture["lean_toolchain"], (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip())

    def test_every_sequence_of_four_over_three_keys_is_present(self):
        found = {tuple(t["deliveries"]) for t in self.fixture["traces"]}
        self.assertLessEqual(set(itertools.product(range(3), repeat=4)), found)
        ids = [t["id"] for t in self.fixture["traces"]]
        self.assertEqual(len(ids), len(set(ids)))

    def test_traces_match_an_independent_count(self):
        """Recompute each trace without the model: a key applies the first time only."""
        for trace in self.fixture["traces"]:
            with self.subTest(trace["id"]):
                seen, duplicate, applied = [], [], []
                for key in trace["deliveries"]:
                    duplicate.append(key in seen)
                    if key not in seen:
                        seen.append(key)
                    applied.append(len(seen))
                self.assertEqual(
                    (trace["duplicate"], trace["applied_after"], trace["seen"]), (duplicate, applied, seen))

    def test_live_lean_output_matches_the_fixture(self):
        olean = common.LEAN_BUILD_LIB / "HummblFormalization" / "IdempotencyExhibit.olean"
        if not olean.is_file() or not (os.environ.get("LEAN") or shutil.which("lean")):
            if os.environ.get("CI", "").lower() in ("1", "true", "yes"):
                self.fail("CI must check the fixture against live Lean")
            self.skipTest("Lean or the compiled IdempotencyExhibit is absent")
        self.assertEqual(
            gen.FIXTURE_PATH.read_text(encoding="utf-8"), gen.render_fixture(gen.build_fixture()))


if __name__ == "__main__":
    unittest.main()
