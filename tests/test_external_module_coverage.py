"""Tests verifying external_check.MODULES stays derived from admit.CORE_MANIFESTS."""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "lean_action_ci.yml"
HEAVY_IMPORT_RE = re.compile(r"^\s*import\s+(?:Mathlib|Physlib|Foundation)\b", re.MULTILINE)
sys.path.insert(0, str(ROOT / "scripts" / "seed_lab"))
import admit  # noqa: E402
import external_check  # noqa: E402


def _is_init_only(lean_path: Path) -> bool:
    src = lean_path.read_text(encoding="utf-8")
    return HEAVY_IMPORT_RE.search(src) is None


class ExternalModuleCoverageTests(unittest.TestCase):
    def test_modules_match_admit_core_manifests_without_drift_or_duplicates(self) -> None:
        expected = [admit.ns_of(spec["module"]) for spec in admit.CORE_MANIFESTS]
        self.assertEqual(len(expected), len(set(expected)), "duplicate entry in CORE_MANIFESTS")
        self.assertEqual(external_check.MODULES, expected)
        self.assertEqual(external_check.admitted_core_modules(), expected)

    def test_every_external_check_module_maps_to_a_lean_source_file(self) -> None:
        for mod in external_check.MODULES:
            lean_path = ROOT / (mod.replace(".", "/") + ".lean")
            self.assertTrue(
                lean_path.is_file(),
                f"external_check module {mod} missing source file {lean_path}",
            )

    def test_previously_omitted_init_only_core_exhibits_are_included(self) -> None:
        self.assertIn("HummblFormalization.InversionExhibit", external_check.MODULES)
        self.assertIn("HummblFormalization.TameSlice", external_check.MODULES)

    def test_ci_init_only_build_steps_cover_all_init_only_core_manifests(self) -> None:
        init_only_core = {
            admit.ns_of(spec["module"])
            for spec in admit.CORE_MANIFESTS
            if _is_init_only(spec["lean"])
        }
        workflow_text = WORKFLOW.read_text(encoding="utf-8")
        build_cmds = re.findall(r"^\s*run:\s*(lake build .+)$", workflow_text, re.MULTILINE)
        self.assertEqual(
            len(build_cmds),
            2,
            "expected Seed Lab and External kernel check Init-only lake build steps",
        )
        for idx, cmd in enumerate(build_cmds):
            built = set(cmd.split()[2:])
            missing = sorted(init_only_core - built)
            self.assertEqual(
                missing,
                [],
                f"CI Init-only lake build step #{idx + 1} missing admitted Init-only core modules: {missing}",
            )


if __name__ == "__main__":
    unittest.main()
