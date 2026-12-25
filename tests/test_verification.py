import io
import subprocess
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "seed_lab"))
import admit
import external_check as external
import statement_identity as identity


class StatementIdentityTests(unittest.TestCase):
    module = "HummblFormalization/Example.lean"
    header = "theorem sample (n : Nat := 0) :\n    n = n"

    def test_binds_complete_active_signature(self):
        source = f"""namespace HummblFormalization.Example
/- nested /- example -/
{self.header} := rfl
-/
def description := r#"example
{self.header} := rfl
"#
namespace Other
{self.header} := rfl
end Other
{self.header} := by rfl
end HummblFormalization.Example
"""
        known = identity.declarations(source, self.module)
        self.assertEqual(known, {"sample": self.header})
        self.assertEqual(identity.declarations(source.replace(" := by rfl", " ∧ True := by simp"),
                                               self.module)["sample"], self.header + " ∧ True")
        self.assertEqual(identity.declarations(source.replace(self.header + " := by rfl", ""),
                                               self.module), {})
        record = {"id": "sample", "name": "sample", "text": self.header,
                  "sha256": identity.digest(self.module, "sample", self.header)}
        self.assertEqual(admit.check_statements(self.module, known, [record]), [])
        self.assertTrue(admit.check_statements("Other.lean", known, [record]))
        self.assertTrue(admit.check_statements(self.module, known, [dict(record, name="other")]))
        prefix = "theorem sample (n : Nat := 0) :"
        truncated = dict(record, text=prefix, sha256=identity.digest(self.module, "sample", prefix))
        self.assertTrue(admit.check_statements(self.module, known, [truncated]))

    def test_let_binding_signature_includes_conclusion(self):
        # Issue #102: a depth-0 let binding in the statement must not truncate
        # extraction; otherwise the conclusion sits outside the frozen text.
        header = ("theorem zombie (s t : Nat) (ws : List Nat) :\n"
                  "    let after := ws.length + s\n"
                  "    after + t >= s")
        source = f"""namespace HummblFormalization.Example
{header} := by
  intro after
  simp
end HummblFormalization.Example
"""
        known = identity.declarations(source, self.module)
        self.assertEqual(known, {"zombie": header})
        record = {"id": "zombie", "name": "zombie", "text": header,
                  "sha256": identity.digest(self.module, "zombie", header)}
        self.assertEqual(admit.check_statements(self.module, known, [record]), [])
        # The review-demonstrated attack: mutate only the conclusion, keep the
        # let-binding prefix intact. Must be rejected.
        attacked = header.replace("after + t >= s", "after = after")
        evil = dict(record, text=attacked,
                    sha256=identity.digest(self.module, "zombie", attacked))
        self.assertTrue(admit.check_statements(self.module, known, [evil]))

    def test_chained_let_bindings_extract_full_signature(self):
        header = ("theorem chained (x : Nat) :\n"
                  "    let a := x\n"
                  "    let b := a + 1\n"
                  "    b > x")
        source = f"""namespace HummblFormalization.Example
{header} := by
  intro a b
  omega
end HummblFormalization.Example
"""
        self.assertEqual(identity.declarations(source, self.module), {"chained": header})

    def test_let_inside_brackets_is_not_depth_zero(self):
        # Bracketed binders and structure instances sit at depth > 0; the let
        # scan must not miscount them, and default arguments must still work.
        header = "theorem sample2 (n : Nat := 0) :\n    n = n"
        source = f"""namespace HummblFormalization.Example
{header} := rfl
end HummblFormalization.Example
"""
        self.assertEqual(identity.declarations(source, self.module), {"sample2": header})

    def test_frontier_identity_includes_body(self):
        src = "namespace HummblFormalization.Example\ndef Frontier.test : Prop :=\n  True\nend\n"
        actual = identity.declarations(src, self.module)["Frontier.test"]
        self.assertEqual(actual, "def Frontier.test : Prop :=\n  True")

    def test_unaccountable_binding_fails_loud(self):
        # A depth-0 let/have without a depth-0 := (e.g. an unassigned tactic
        # have inside a type-level by block) leaves the binding counter open,
        # so the proof boundary is consumed as the binding's := and extraction
        # never terminates. Must raise rather than silently drop the statement.
        header = ("theorem exotic (x : Nat) :\n"
                  "    let a := x\n"
                  "    a = a")
        # Truncated source: declaration text ends before the proof boundary,
        # simulating an unaccountable binding swallowing the real boundary.
        source = f"""namespace HummblFormalization.Example
{header}
end HummblFormalization.Example
"""
        with self.assertRaises(ValueError):
            identity.declarations(source, self.module)

    def test_explicit_namespace_override_extracts_distinct_namespace(self):
        source = f"""namespace HummblFormalization.CustomNs
{self.header} := by rfl
end HummblFormalization.CustomNs
"""
        self.assertEqual(identity.declarations(source, self.module), {})
        self.assertEqual(
            identity.declarations(source, self.module, namespace="HummblFormalization.CustomNs"),
            {"sample": self.header},
        )


class AdmissionTests(unittest.TestCase):
    def run_admission(self, *args):
        with patch.object(sys, "argv", ["admit.py", *args]), \
             redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            return admit.main()

    def test_static_without_lake_checks_base120_claims(self):
        with patch.object(admit.shutil, "which", return_value=None):
            self.assertEqual(self.run_admission("--static-only"), 0)
            check_ids = admit.check_claim_ids
            def missing_p1(records, claims):
                return check_ids(records, {k: v for k, v in claims.items() if k != "BASE120-P1"})
            with patch.object(admit, "check_claim_ids", side_effect=missing_p1):
                self.assertNotEqual(self.run_admission("--static-only"), 0)

    def test_required_import_and_zero_verdicts_fail(self):
        with patch.object(admit.shutil, "which", return_value="lake"), \
             patch.object(admit, "module_importable", return_value=False), \
             patch.object(admit, "collect_axioms", return_value="fixture import failed") as collect:
            self.assertNotEqual(self.run_admission(), 0)
            collect.assert_not_called()
            self.assertNotEqual(self.run_admission("--require-module", "HummblFormalization.SeedLab"), 0)
            self.assertEqual(collect.call_args.args[0], "HummblFormalization/SeedLab.lean")
            self.assertNotEqual(self.run_admission("--require-all-core"), 0)

    def test_custom_namespace_uses_import_module_and_decl_namespace_for_axioms(self):
        fake = subprocess.CompletedProcess(
            ["lake", "env", "lean", "--stdin"],
            0,
            stdout=(
                "'HummblFormalization.McShea.goalDirected_of_plastic'' does not depend on any axioms\n"
                "'HummblFormalization.McShea.goalDirected_of_plastic_prop'' depends on axioms: [propext, Quot.sound]\n"
            ),
            stderr="",
        )
        with patch.object(admit.subprocess, "run", return_value=fake) as run_mock:
            verdicts = admit.collect_axioms(
                "HummblFormalization/Basic.lean",
                ["goalDirected_of_plastic'", "goalDirected_of_plastic_prop'"],
                decl_ns="HummblFormalization.McShea",
            )
        self.assertEqual(
            verdicts,
            {
                "HummblFormalization.McShea.goalDirected_of_plastic'": [],
                "HummblFormalization.McShea.goalDirected_of_plastic_prop'": [
                    "Quot.sound",
                    "propext",
                ],
            },
        )
        stdin_text = run_mock.call_args.kwargs["input"]
        self.assertIn("import HummblFormalization.Basic\n", stdin_text)
        self.assertIn("#print axioms HummblFormalization.McShea.goalDirected_of_plastic'\n", stdin_text)
        self.assertIn("#print axioms HummblFormalization.McShea.goalDirected_of_plastic_prop'\n", stdin_text)

    def test_manifest_namespace_mismatch_fails_closed(self):
        basic_spec = next(
            s for s in admit.CORE_MANIFESTS if s["module"] == "HummblFormalization/Basic.lean"
        )
        seedlab_spec = next(
            s for s in admit.CORE_MANIFESTS if s["module"] == "HummblFormalization/SeedLab.lean"
        )

        def run_with_manifest(target_spec, mutate):
            with tempfile.TemporaryDirectory() as tmp:
                bad_manifest = Path(tmp) / "admitted.json"
                data = admit.json.loads(target_spec["admitted"].read_text(encoding="utf-8"))
                mutate(data)
                bad_manifest.write_text(admit.json.dumps(data), encoding="utf-8")
                patched = [
                    dict(s, admitted=bad_manifest) if s["module"] == target_spec["module"] else s
                    for s in admit.CORE_MANIFESTS
                ]
                err_buf = io.StringIO()
                with patch.object(admit, "CORE_MANIFESTS", patched), \
                     patch.object(admit.shutil, "which", return_value=None), \
                     patch.object(sys, "argv", ["admit.py", "--static-only"]), \
                     redirect_stdout(io.StringIO()), redirect_stderr(err_buf):
                    rc = admit.main()
                return rc, err_buf.getvalue()

        # 1. Spec declares namespace, manifest declares a different namespace.
        rc, err = run_with_manifest(
            basic_spec, lambda d: d.__setitem__("namespace", "HummblFormalization.WrongNs")
        )
        self.assertNotEqual(rc, 0)
        self.assertIn("namespace mismatch", err)

        # 2. Spec declares namespace, manifest omits namespace.
        rc, err = run_with_manifest(basic_spec, lambda d: d.pop("namespace", None))
        self.assertNotEqual(rc, 0)
        self.assertIn("namespace mismatch", err)

        # 3. Spec omits namespace, manifest adds a conflicting namespace.
        rc, err = run_with_manifest(
            seedlab_spec, lambda d: d.__setitem__("namespace", "HummblFormalization.WrongNs")
        )
        self.assertNotEqual(rc, 0)
        self.assertIn("unexpected namespace", err)


MINIMAL_NDJSON = (
    b'{"in":1,"str":{"pre":0,"str":"Built"}}\n'
    b'{"in":2,"str":{"pre":1,"str":"ok"}}\n'
    b'{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":0}}\n'
)


class ExternalCheckTests(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.root = Path(self.stack.enter_context(tempfile.TemporaryDirectory()))
        for group in ("good", "bad"):
            (self.root / group).mkdir()
            (self.root / group / "case.ndjson").touch()
        self.binary = self.root / "fixture"
        self.binary.touch()
        self.absent = self.root / "missing"
        self.paths = {"Built": self.binary, "Optional": self.absent}
        for name, value in {
            "MODULES": list(self.paths), "ARENA_DIR": self.root, "OUT_DIR": self.root,
            "olean_path": self.paths.get, "module_importable": lambda _: True,
            "find_kernel": lambda _: "kernel", "find_nanoda": lambda _: None,
            "find_sokonanoda": lambda _: None,
        }.items():
            self.stack.enter_context(patch.object(external, name, value))
        self.stack.enter_context(patch.object(external.shutil, "which", return_value="lake"))

    def run_check(self, *args, reject_bad=False, runner=None):
        def run(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(MINIMAL_NDJSON)
            rejected = cmd[0] == "kernel" and Path(cmd[1]).parent.name == "bad" and reject_bad
            return subprocess.CompletedProcess(cmd, int(rejected), b"", b"")
        with patch.object(external, "run", runner or run), \
             patch.object(sys, "argv", ["external_check.py", "--exporter", str(self.binary), *args]), \
             redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            return external.main()

    def test_combined_mode_preserves_each_stage_result(self):
        self.assertEqual(self.run_check("--soundness", "--require-module", "Built", reject_bad=True), 0)
        self.assertNotEqual(self.run_check("--soundness-only"), 0)
        self.assertNotEqual(self.run_check("--soundness", "--require-module", "Built"), 0)
        self.assertNotEqual(self.run_check("--soundness", "--require-module", "Optional", reject_bad=True), 0)

    def test_partial_export_preserves_retained_artifact(self):
        retained = self.root / "Built.export"
        retained.write_bytes(b"previous complete export")

        def fail_export(cmd, **kwargs):
            kwargs["stdout"].write(b"partial")
            return subprocess.CompletedProcess(cmd, 1, b"", b"")

        for options in [(), ("--keep-exports",)]:
            with self.subTest(options=options):
                before = set(self.root.iterdir())
                self.assertNotEqual(self.run_check(*options, runner=fail_export), 0)
                self.assertEqual(retained.read_bytes(), b"previous complete export")
                self.assertEqual(set(self.root.iterdir()), before)

    def test_retained_export_is_published_after_check(self):
        retained = self.root / "Built.export"
        retained.write_bytes(b"old")
        def check(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(MINIMAL_NDJSON)
            elif cmd[0] == "kernel":
                self.assertEqual(Path(cmd[1]).read_bytes(), MINIMAL_NDJSON)
                self.assertEqual(retained.read_bytes(), b"old")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        self.assertEqual(self.run_check("--keep-exports", runner=check), 0)
        self.assertEqual(retained.read_bytes(), MINIMAL_NDJSON)

    def test_optional_export_deadline_keeps_required_verdict(self):
        self.paths["Optional"] = self.binary
        def expire_optional(cmd, **kwargs):
            if "stdout" in kwargs and cmd[-1] == "Optional":
                kwargs["stdout"].write(b"partial")
                raise subprocess.TimeoutExpired(cmd, 5)
            if "stdout" in kwargs:
                kwargs["stdout"].write(MINIMAL_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        before = set(self.root.iterdir())
        self.assertEqual(self.run_check("--require-module", "Built", runner=expire_optional), 0)
        self.assertNotEqual(self.run_check("--require-module", "Optional", runner=expire_optional), 0)
        self.assertEqual(set(self.root.iterdir()), before)

    def test_overlapping_runs_read_their_own_exports(self):
        inner_ndjson = (
            b'{"in":1,"str":{"pre":0,"str":"Inner"}}\n'
            b'{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}\n'
        )
        outer_ndjson = (
            b'{"in":1,"str":{"pre":0,"str":"Outer"}}\n'
            b'{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}\n'
        )
        observed = []
        def inner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(inner_ndjson)
            if cmd[0] == "kernel":
                observed.append(Path(cmd[1]).read_bytes())
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        def outer(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(outer_ndjson)
            if cmd[0] == "kernel":
                self.assertEqual(self.run_check(runner=inner), 0)
                observed.append(Path(cmd[1]).read_bytes())
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        before = set(self.root.iterdir())
        self.assertEqual(self.run_check(runner=outer), 0)
        self.assertEqual(observed, [inner_ndjson, outer_ndjson])
        self.assertEqual(set(self.root.iterdir()), before)

    def test_arena_timeout_decline_and_crash_are_distinct(self):
        for name in ("decline", "crash", "timeout"):
            (self.root / "good" / (name + ".ndjson")).touch()

        def checker(path, timeout):
            if path.stem == "timeout":
                raise subprocess.TimeoutExpired(["kernel"], timeout)
            if path.stem == "decline":
                return 2
            if path.stem == "crash":
                return -9
            return int(path.parent.name == "bad")

        output = io.StringIO()
        with redirect_stdout(output):
            self.assertEqual(external.run_soundness({"fixture": checker}, self.root), 0)
        self.assertIn("1 declined", output.getvalue())
        self.assertIn("1 timed out", output.getvalue())
        self.assertIn("rc=-9", output.getvalue())
        self.assertIn("timeout.ndjson", output.getvalue())

    def test_each_checker_must_discriminate_in_both_directions(self):
        corner = self.root / "good" / "corner-cases"
        corner.mkdir()
        (corner / "policy.ndjson").touch()
        checkers = {
            "accept-only": lambda path, _: 2 if path.parent.name == "bad" else 0,
            "reject-only": lambda path, _: 2 if path.parent.name == "good" else 1,
        }
        with redirect_stdout(io.StringIO()):
            self.assertNotEqual(external.run_soundness(checkers, self.root), 0)
            for name, checker in checkers.items():
                with self.subTest(name=name):
                    self.assertNotEqual(external.run_soundness({name: checker}, self.root), 0)

    def test_no_module_verdict_and_empty_arena_fail(self):
        self.paths["Built"] = self.absent
        self.assertNotEqual(self.run_check(), 0)
        (self.root / "bad" / "case.ndjson").unlink()
        self.assertNotEqual(self.run_check("--soundness-only", reject_bad=True), 0)


if __name__ == "__main__":
    unittest.main()
