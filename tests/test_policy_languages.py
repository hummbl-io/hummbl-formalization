"""Tests for tests/policy_languages/run.py. No policy tool is needed."""
import contextlib
import importlib.util
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("policy_run", HERE / "policy_languages" / "run.py")
run = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(run)


class PolicyLanguages(unittest.TestCase):
    def check(self, *answers):
        """Result for Dafny when the good copy and its two broken copies answer like this."""
        name, _, faults = run.LANGUAGES["dafny"]
        ask = mock.Mock(side_effect=answers)
        with mock.patch.dict(run.LANGUAGES, {"dafny": (name, ask, faults)}):
            return run.check("dafny")[0]

    def test_lean_wrote_all_twelve_answers(self):
        self.assertEqual(len(run.expected()), 12)
        self.assertEqual(sum(run.expected().values()), 6)

    def test_every_fault_can_be_planted(self):
        for language, (name, _, faults) in run.LANGUAGES.items():
            source = (HERE / "policy_languages" / name).read_text(encoding="utf-8")
            self.assertTrue(faults, language)
            for label, old, new in faults:
                self.assertEqual(source.count(old), 1, f"{language} {label}")
                self.assertNotEqual(old, new)

    def test_reads_each_way_of_printing_a_row(self):
        got = run.rows('noise\nMode.normal Tier.readOnly true\n"ROW haltAll mutating FALSE"\n')
        self.assertEqual(got, {("normal", "readOnly"): True, ("haltAll", "mutating"): False})
        with self.assertRaises(ValueError):
            run.rows("normal readOnly true\nnormal readOnly true")

    def test_only_a_match_with_both_faults_caught_passes(self):
        good = run.expected()
        flipped = {**good, ("haltAll", "readOnly"): True}
        short = dict(list(good.items())[:11])
        self.assertEqual(self.check((good, ""), (flipped, ""), (good, "a proof failed")), "pass")
        for answers in ([(flipped, "")], [(short, "")], [({}, "")], [(good, "a proof failed")],
                        [({**good, ("x", "y"): True}, "")],
                        [(good, ""), (good, "")],  # table fault not caught
                        [(good, ""), ({}, "")],  # broken copy did not run
                        [(good, ""), ({**good, ("normal", "mutating"): False}, "")],  # a different answer changed
                        [(good, ""), (flipped, ""), (flipped, "a proof failed")],  # the table changed too
                        [(good, ""), (flipped, ""), (good, "")]):  # two-key fault not caught
            self.assertEqual(self.check(*answers), "FAIL", answers)

    def test_answers_printed_before_a_crash_do_not_count(self):
        table = "\n".join(f"{m} {t} {str(a).lower()}" for (m, t), a in run.expected().items())
        done = lambda out, code: subprocess.CompletedProcess([], code, out, "")
        proved = done("finished with 5 verified, 0 errors", 0)
        cases = [(run.dafny, [proved, done(table, 134)]), (run.tla, [done(table, 134)]),
                 (run.dafny, [done("finished with 5 verified, 0 errors", 134)]),
                 (run.cedar, [done("ALLOW", 134)]), (run.cedar, [done("DENY", 0)])]
        for ask, results in cases:
            with tempfile.TemporaryDirectory() as work, mock.patch.object(run, "tool", return_value="x"), \
                    mock.patch.object(run, "call", side_effect=results), self.assertRaisesRegex(ValueError, "exit code"):
                ask(HERE / "policy_languages" / "KillSwitch.tla", Path(work))

    def test_only_a_real_proof_failure_counts_as_one(self):
        done = lambda out, code: subprocess.CompletedProcess([], code, out, "")
        ran = done("", 0)
        cases = [(run.dafny, [done("finished with 5 verified, 0 errors", 0), ran], ""),
                 (run.dafny, [done("finished with 4 verified, 1 error", 4), ran], "a proof failed"),
                 (run.dafny, [done("finished with 0 verified, 0 errors", 0), ran], None),
                 (run.dafny, [done("finished with 4 verified, 0 errors, 1 time out", 4), ran], None),
                 (run.dafny, [done("", 4), ran], None),
                 (run.tla, [done("No error has been found", 0)], ""),
                 (run.tla, [done("", 13)], "the two-key rule does not hold"),
                 (run.tla, [done("", 0)], None)]
        program = HERE / "policy_languages" / "KillSwitch.tla"
        for ask, results, want in cases:
            with tempfile.TemporaryDirectory() as work, mock.patch.object(run, "tool", return_value="x"), \
                    mock.patch.object(run, "call", side_effect=results):
                if want is None:
                    with self.assertRaisesRegex(ValueError, "no clear result"):
                        ask(program, Path(work))
                else:
                    self.assertEqual(ask(program, Path(work))[1], want)

    def test_a_repeated_language_cannot_hide_a_failure(self):
        with mock.patch.object(run, "check", side_effect=[("FAIL", ""), ("pass", "")]), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(run.main(["rego", "rego"]), 1)

    def test_a_missing_dotnet_is_reported_as_a_missing_tool(self):
        with tempfile.TemporaryDirectory() as folder:
            binary = Path(folder, "Dafny.dll")
            binary.touch()
            with mock.patch.dict(os.environ, {"DAFNY": str(binary), "DOTNET": "/no/such/dotnet"}), \
                    self.assertRaisesRegex(run.NotRun, "dotnet"):
                run.dafny(HERE / "policy_languages" / "kill_switch.dfy", Path(folder))

    def test_a_missing_tool_is_not_a_pass(self):
        with mock.patch.dict(os.environ, {"OPA": "/no/such/opa"}), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(run.main(["rego"]), 1)
            self.assertEqual(run.main(["cobol"]), 2)
        self.assertIn("not run", out.getvalue())


if __name__ == "__main__":
    unittest.main()
