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
import generate_numeral_fixture as gen  # noqa: E402


def value(digits):
    return sum(d * 120**i for i, d in enumerate(reversed(digits)))


class NumeralVectorTests(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads(gen.FIXTURE_PATH.read_text(encoding="utf-8"))

    def assert_canonical(self, digits):
        self.assertTrue(digits and all(0 <= d < 120 for d in digits))
        self.assertTrue(digits == [0] or digits[0] != 0, digits)

    def test_emitter_has_no_forbidden_tokens(self):
        src = gen.EMIT_LEAN.read_text(encoding="utf-8")
        self.assertEqual(admit.check_forbidden(src, gen.EMIT_LEAN.name), [])

    def test_fixture_names_the_exact_model_it_came_from(self):
        self.assertEqual(self.fixture["module_sha256"], {gen.EXHIBIT: common.file_sha256(ROOT / gen.EXHIBIT)})

    def test_vectors_match_python_arithmetic(self):
        self.assertGreater(len(self.fixture["roundtrip"]), 190)
        self.assertGreater(len(self.fixture["mul"]), 150)
        for case in self.fixture["roundtrip"]:
            self.assertEqual(value(case["digits"]), case["n"])
            self.assert_canonical(case["digits"])
        for group, op in (("add", int.__add__), ("mul", int.__mul__)):
            for case in self.fixture[group]:
                self.assertEqual(value(case["result"]), op(value(case["a"]), value(case["b"])))
                self.assertLess(value(case["result"]), 2**31)
                self.assert_canonical(case["result"])

    def test_live_lean_output_matches_the_fixture(self):
        olean = common.LEAN_BUILD_LIB / "HummblFormalization" / "PositionalNumeralExhibit.olean"
        if not olean.is_file() or not (os.environ.get("LEAN") or shutil.which("lean")):
            if os.environ.get("CI", "").lower() in ("1", "true", "yes"):
                self.fail("CI must check the fixture against live Lean")
            self.skipTest("Lean or the compiled PositionalNumeralExhibit is absent")
        self.assertEqual(gen.FIXTURE_PATH.read_text(encoding="utf-8"), gen.render(gen.build_fixture()))


if __name__ == "__main__":
    unittest.main()
