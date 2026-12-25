"""Tests verifying external_check.MODULES stays derived from admit.CORE_MANIFESTS."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "seed_lab"))
import admit  # noqa: E402
import external_check  # noqa: E402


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


if __name__ == "__main__":
    unittest.main()
