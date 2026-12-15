"""Negative cases for the comparison's proof and selection boundaries."""

import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import compare


class ComparisonTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        # Avoid compiling Lean for injected subprocess outcomes.
        self.verifier = compare.Verifier.__new__(compare.Verifier)
        self.verifier.work = Path(self.temp.name)
        self.verifier.env = {}
        self.verifier.logs = []

    def test_timeout_is_unresolved_and_logs_partial_stdout(self):
        with patch(
            "subprocess.run",
            side_effect=subprocess.TimeoutExpired(["lean", "--stdin"], timeout=60, output=b"partial"),
        ):
            result = compare.attempt(self.verifier, 1, "left3", "normal")
        self.assertEqual(result["execution_result"], "timeout")
        self.assertEqual(result["formal_result"], "unresolved")
        self.assertFalse(result["accepted"])
        self.assertEqual(self.verifier.logs[result["log"]]["stdout"], "partial")

    def test_successful_process_with_forbidden_axiom_is_rejected(self):
        out = (
            f"'{compare.NS}.fixed' depends on axioms: [sorryAx]\n"
            f"'{compare.NS}.malformed' depends on axioms: [propext]\n"
        )
        with patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, out, "")):
            result = compare.attempt(self.verifier, 1, "left3", "normal")
        self.assertFalse(result["accepted"])
        self.assertIn("forbidden", result["reason"])
        self.assertEqual(result["formal_result"], "unresolved")

    def test_stale_evidence_does_not_trigger_compilation(self):
        with patch("subprocess.run", side_effect=AssertionError("unexpected compiler invocation")):
            result = compare.attempt(self.verifier, 1, "right3", "stale")
        self.assertFalse(result["accepted"])
        self.assertEqual(result["execution_result"], "not_run")
        self.assertNotEqual(result["candidate_id"], result["evidence_candidate_id"])

    def test_missing_axiom_verdict_rejects_zero_exit(self):
        with patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, "", "")):
            result = compare.attempt(self.verifier, 1, "plain", "normal")
        self.assertFalse(result["accepted"])
        self.assertIn("no axiom verdict", result["reason"])


if __name__ == "__main__":
    unittest.main()
