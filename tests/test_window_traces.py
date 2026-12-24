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
import generate_window_fixture as gen  # noqa: E402
from generate_idempotency_fixture import render_fixture  # noqa: E402


class WindowTraceTests(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads(gen.FIXTURE_PATH.read_text(encoding="utf-8"))

    def test_emitter_has_no_forbidden_tokens(self):
        src = gen.EMIT_LEAN.read_text(encoding="utf-8")
        self.assertEqual(admit.check_forbidden(src, gen.EMIT_LEAN.name), [])

    def test_fixture_names_the_exact_model_it_came_from(self):
        self.assertEqual(self.fixture["module_sha256"], {gen.EXHIBIT: common.file_sha256(ROOT / gen.EXHIBIT)})

    def test_traces_match_an_independent_count(self):
        """Try every aligned start up to the last event, without the model."""
        self.assertEqual(len(self.fixture["traces"]), 565)
        for trace in self.fixture["traces"]:
            size, slide, times = trace["size"], trace["slide"], trace["times"]
            counts = [[s, sum(s <= t < s + size for t in times)] for s in range(0, max(times) + 1, slide)]
            with self.subTest(size=size, slide=slide, times=times):
                self.assertEqual(trace["windows"], [c for c in counts if c[1]])

    def test_live_lean_output_matches_the_fixture(self):
        olean = common.LEAN_BUILD_LIB / "HummblFormalization" / "WindowExhibit.olean"
        if not olean.is_file() or not (os.environ.get("LEAN") or shutil.which("lean")):
            if os.environ.get("CI", "").lower() in ("1", "true", "yes"):
                self.fail("CI must check the fixture against live Lean")
            self.skipTest("Lean or the compiled WindowExhibit is absent")
        self.assertEqual(gen.FIXTURE_PATH.read_text(encoding="utf-8"), render_fixture(gen.build_fixture()))


if __name__ == "__main__":
    unittest.main()
