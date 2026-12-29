import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "seed_lab"))
import ci_timing_report as timing_report
import external_check as external


def _make_ndjson(*const_names: str) -> bytes:
    """Build minimal valid lean4export v3.1.0 NDJSON declaring each dotted name."""
    lines = ['{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}']
    name_ids: dict[tuple[str, ...], int] = {(): 0}
    next_id = 1

    def intern(parts: tuple[str, ...]) -> int:
        nonlocal next_id
        if parts in name_ids:
            return name_ids[parts]
        pre = intern(parts[:-1])
        nid = next_id
        next_id += 1
        name_ids[parts] = nid
        seg = parts[-1]
        if seg.isdigit():
            lines.append(json.dumps({"in": nid, "num": {"pre": pre, "i": int(seg)}}))
        else:
            lines.append(json.dumps({"in": nid, "str": {"pre": pre, "str": seg}}))
        return nid

    for cname in const_names:
        nid = intern(tuple(cname.split(".")))
        lines.append(json.dumps({"thm": {"all": [nid], "levelParams": [], "name": nid, "type": 0, "value": 0}}))
    return ("\n".join(lines) + "\n").encode("utf-8")


BUILT_NDJSON = _make_ndjson("Built.thm1")
AGG_AB_NDJSON = _make_ndjson("BuiltA.thm1", "BuiltB.thm1")


class ExternalCheckTimingTests(unittest.TestCase):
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
            "MODULES": list(self.paths),
            "ARENA_DIR": self.root,
            "OUT_DIR": self.root,
            "olean_path": self.paths.get,
            "module_importable": lambda _: True,
            "find_kernel": lambda _: "kernel",
            "find_nanoda": lambda _: None,
            "find_sokonanoda": lambda _: None,
        }.items():
            self.stack.enter_context(patch.object(external, name, value))
        self.stack.enter_context(patch.object(external.shutil, "which", return_value="lake"))

    def _run_check(self, *args, reject_bad=True, runner=None):
        def default_run(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(BUILT_NDJSON)
            rejected = cmd[0] == "kernel" and Path(cmd[1]).parent.name == "bad" and reject_bad
            return subprocess.CompletedProcess(cmd, int(rejected), b"", b"")

        stdout = io.StringIO()
        stderr = io.StringIO()
        with patch.object(external, "run", runner or default_run), \
             patch.object(sys, "argv", ["external_check.py", "--exporter", str(self.binary), *args]), \
             redirect_stdout(stdout), redirect_stderr(stderr):
            rc = external.main()
        return rc, stdout.getvalue(), stderr.getvalue()

    def test_format_duration_scales(self):
        self.assertEqual(external.format_duration(-1.0), "0.0s")
        self.assertEqual(external.format_duration(12.34), "12.3s")
        self.assertEqual(external.format_duration(125.5), "2m 5.5s")
        self.assertEqual(external.format_duration(3725.2), "1h 02m 5.2s")

    def test_timing_json_and_summary_md_emitted(self):
        out_dir = self.root / "reports"
        timing_json = out_dir / "timing.json"
        summary_md = out_dir / "summary.md"
        rc, stdout, _ = self._run_check(
            "--soundness",
            "--require-module",
            "Built",
            "--timing-json",
            str(timing_json),
            "--summary-md",
            str(summary_md),
            "--step-budget-seconds",
            "4500",
        )
        self.assertEqual(rc, 0)
        self.assertIn("elapsed=", stdout)
        self.assertIn("PASS Built", stdout)
        self.assertIn("export=", stdout)

        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], external.TIMING_SCHEMA)
        self.assertTrue(data["complete"])
        self.assertEqual(data["phase"], "done")
        self.assertEqual(data["exit_code"], 0)
        self.assertEqual(data["step_budget_seconds"], 4500.0)
        self.assertEqual(
            data["summary"],
            {"passed": 1, "skipped": 1, "failed": 0, "failure_messages": 0},
        )
        self.assertEqual(data["soundness"]["total_cases"], 2)
        self.assertIn("kernel", data["soundness"]["checkers"])
        kernel = data["soundness"]["checkers"]["kernel"]
        self.assertEqual(kernel["cases"], 2)
        self.assertEqual((kernel["verdicts"], kernel["no_verdict"]), (2, 0))
        self.assertEqual((kernel["ordinary_accepts"], kernel["ordinary_cases"]), (1, 1))
        self.assertEqual((kernel["bad_rejects"], kernel["bad_cases"]), (1, 1))

        by_mod = {m["module"]: m for m in data["modules"]}
        self.assertEqual(by_mod["Built"]["status"], "pass")
        self.assertEqual(by_mod["Built"]["export_bytes"], len(BUILT_NDJSON))
        self.assertIn("kernel", by_mod["Built"]["checkers_s"])
        self.assertEqual(by_mod["Optional"]["status"], "skip")

        md = summary_md.read_text(encoding="utf-8")
        self.assertIn("## External Kernel Check Timing", md)
        self.assertIn("### Arena Soundness Suite", md)
        for output in (md, stdout):
            self.assertIn("2/2 attempts with a verdict", output)
            self.assertIn("Ordinary good cases accepted 1/1, bad cases rejected 1/1", output)
        self.assertIn("### Admitted Modules", md)
        self.assertIn("`Built`", md)

    def test_timing_emitted_on_failure_and_soft_warn(self):
        out_dir = self.root / "reports"
        timing_json = out_dir / "fail-timing.json"
        summary_md = out_dir / "fail-summary.md"
        clock = iter([100.0, 100.0, 101.0, 102.0, 103.0, 104.0, 110.0, 120.0])
        with patch.object(external.time, "monotonic", side_effect=lambda: next(clock, 200.0)):
            rc, stdout, _ = self._run_check(
                "--soundness-only",
                "--timing-json",
                str(timing_json),
                "--summary-md",
                str(summary_md),
                "--warn-seconds",
                "1.0",
                reject_bad=False,
            )
        self.assertNotEqual(rc, 0)
        self.assertIn("TIMING WARN:", stdout)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(data["exit_code"], rc)
        kernel = data["soundness"]["checkers"]["kernel"]
        self.assertEqual((kernel["wrong"], kernel["verdicts"], kernel["no_verdict"]), (1, 2, 0))
        self.assertEqual((kernel["bad_rejects"], kernel["bad_cases"]), (0, 1))
        self.assertIn("soft warning threshold", summary_md.read_text(encoding="utf-8"))

    def test_previous_timing_record_does_not_invent_rejection_counts(self):
        legacy = {
            "cases": 230, "correct": 137, "wrong": 0,
            "declined": 4, "timeouts": 0, "errors": 89,
        }
        md = external.render_timing_markdown({
            "soundness": {"total_cases": 230, "checkers": {"nanoda": legacy}},
        })
        self.assertIn("137/230 attempts with a verdict, 93 without a verdict", md)
        self.assertIn("breakdown unavailable", md)
        self.assertNotIn("bad cases rejected", md)

    def test_empty_summary_path_is_noop(self):
        rc, _, _ = self._run_check("--soundness-only", "--summary-md", "", "--timing-json", "")
        self.assertEqual(rc, 0)

    def test_require_checker_succeeds_when_present_and_records_telemetry(self):
        timing_json = self.root / "reports" / "req-ok.json"
        summary_md = self.root / "reports" / "req-ok.md"
        rc, _, stderr = self._run_check(
            "--soundness",
            "--require-checker",
            "kernel",
            "--timing-json",
            str(timing_json),
            "--summary-md",
            str(summary_md),
        )
        self.assertEqual(rc, 0)
        self.assertEqual(stderr, "")
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(
            data["checkers"],
            {"active": ["kernel"], "required": ["kernel"], "missing_required": []},
        )
        md = summary_md.read_text(encoding="utf-8")
        self.assertIn("Checkers: leanchecker + kernel", md)
        self.assertNotIn("Coverage Failure", md)

    def test_require_checker_fails_visibly_when_missing(self):
        for mode_args in (
            ("--require-module", "Built"),
            ("--soundness-only",),
        ):
            with self.subTest(mode_args=mode_args):
                timing_json = self.root / "reports" / f"req-miss-{len(mode_args)}.json"
                summary_md = self.root / "reports" / f"req-miss-{len(mode_args)}.md"
                rc, _, stderr = self._run_check(
                    *mode_args,
                    "--require-checker",
                    "nanoda",
                    "--require-checker",
                    "sokonanoda",
                    "--require-checker",
                    "kernel",
                    "--timing-json",
                    str(timing_json),
                    "--summary-md",
                    str(summary_md),
                )
                self.assertEqual(rc, 2)
                self.assertIn("EXTERNAL CHECK FAIL: required external checker(s) unavailable", stderr)
                self.assertIn("nanoda, sokonanoda", stderr)
                data = json.loads(timing_json.read_text(encoding="utf-8"))
                self.assertEqual(data["exit_code"], 2)
                self.assertEqual(
                    data["checkers"],
                    {
                        "active": ["kernel"],
                        "required": ["nanoda", "sokonanoda", "kernel"],
                        "missing_required": ["nanoda", "sokonanoda"],
                    },
                )
                md = summary_md.read_text(encoding="utf-8")
                self.assertIn("Coverage Failure", md)
                self.assertIn("`nanoda`", md)
                self.assertIn("`sokonanoda`", md)


class ExternalCheckerPinContractTests(unittest.TestCase):
    def setUp(self):
        self.repo_root = Path(__file__).resolve().parents[1]
        self.workflow = (self.repo_root / ".github" / "workflows" / "lean_action_ci.yml").read_text(
            encoding="utf-8"
        )
        self.pins_md = (self.repo_root / "research" / "PINS.md").read_text(encoding="utf-8")
        self.builder = self.repo_root / "scripts" / "seed_lab" / "build_external_checker.sh"

    def test_workflow_pins_all_external_checkers_without_silent_fallbacks(self):
        self.assertTrue(self.builder.is_file())
        self.assertNotIn("|| exit 0", self.workflow)
        for env_var in ("NANODA_COMMIT", "SOKONANODA_COMMIT", "ARENA_OFFICIAL_COMMIT"):
            match = re.search(rf'^\s*{env_var}:\s*"([0-9a-f]{{40}})"\s*$', self.workflow, re.MULTILINE)
            self.assertIsNotNone(match, f"{env_var} must be pinned to a 40-char lowercase hex SHA")
            self.assertIn(
                match.group(1),
                self.pins_md,
                f"research/PINS.md must document {env_var}={match.group(1)}",
            )
        for checker in ("nanoda", "sokonanoda", "kernel"):
            self.assertIn(f"--require-checker {checker}", self.workflow)

    def test_build_external_checker_fails_visibly_on_bad_pin_and_missing_tool(self):
        bash_bin = shutil.which("bash")
        if os.name != "posix" or bash_bin is None:
            self.skipTest("POSIX bash required to execute build_external_checker.sh")
        with tempfile.TemporaryDirectory() as tmp:
            summary = Path(tmp) / "step-summary.md"
            env = dict(os.environ, GITHUB_STEP_SUMMARY=str(summary))
            # 1. Floating ref (not 40-hex SHA) must be rejected visibly.
            proc = subprocess.run(
                [
                    bash_bin,
                    str(self.builder),
                    "--name", "nanoda",
                    "--repo", "https://example.invalid/nanoda_lib",
                    "--commit", "main",
                    "--dir", str(Path(tmp) / "nanoda"),
                    "--binary", "target/release/nanoda_bin",
                    "--kind", "cargo",
                ],
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("EXTERNAL CHECKER BUILD FAIL: nanoda", proc.stderr)
            self.assertIn("40-character lowercase hex SHA", proc.stderr)
            md = summary.read_text(encoding="utf-8")
            self.assertIn("### External Checker Build Failure", md)
            self.assertIn("Coverage Failure", md)

            # 2. Missing cargo on PATH must fail visibly (never silently exit 0).
            summary2 = Path(tmp) / "step-summary-2.md"
            fake_bin = Path(tmp) / "bin"
            fake_bin.mkdir()
            for tool in ("git", "rm", "mkdir", "cat", "tr", "dirname"):
                resolved = shutil.which(tool)
                if resolved:
                    os.symlink(resolved, fake_bin / tool)
            env2 = dict(os.environ, PATH=str(fake_bin), GITHUB_STEP_SUMMARY=str(summary2))
            proc2 = subprocess.run(
                [
                    bash_bin,
                    str(self.builder),
                    "--name", "nanoda",
                    "--repo", "https://example.invalid/nanoda_lib",
                    "--commit", "a" * 40,
                    "--dir", str(Path(tmp) / "nanoda2"),
                    "--binary", "target/release/nanoda_bin",
                    "--kind", "cargo",
                ],
                env=env2,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(proc2.returncode, 0)
            self.assertIn("cargo unavailable", proc2.stderr)
            self.assertIn("cargo unavailable", summary2.read_text(encoding="utf-8"))

            # 3. Real local git repo + fake cargo verifies pinned checkout, cache hit,
            #    dirty-tree invalidation, commit-bump invalidation, and build-failure summary.
            fake_repo = Path(tmp) / "upstream"
            fake_repo.mkdir()
            git_env = dict(
                os.environ,
                GIT_AUTHOR_NAME="test",
                GIT_AUTHOR_EMAIL="test@example.invalid",
                GIT_COMMITTER_NAME="test",
                GIT_COMMITTER_EMAIL="test@example.invalid",
            )
            subprocess.run(["git", "init", "-q"], cwd=fake_repo, check=True)
            subprocess.run(
                ["git", "config", "uploadpack.allowAnySHA1InWant", "true"],
                cwd=fake_repo,
                check=True,
            )
            (fake_repo / "Cargo.toml").write_text('[package]\nname = "dummy"\n', encoding="utf-8")
            (fake_repo / "Cargo.lock").write_text("# lock\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=fake_repo, check=True)
            subprocess.run(
                [
                    "git",
                    "-c", "core.hooksPath=/dev/null",
                    "-c", "commit.gpgsign=false",
                    "commit", "-q", "-m", "chore(test): v1",
                ],
                cwd=fake_repo,
                env=git_env,
                check=True,
            )
            sha1 = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=fake_repo, text=True).strip()

            (fake_repo / "Cargo.toml").write_text('[package]\nname = "dummy2"\n', encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=fake_repo, check=True)
            subprocess.run(
                [
                    "git",
                    "-c", "core.hooksPath=/dev/null",
                    "-c", "commit.gpgsign=false",
                    "commit", "-q", "-m", "chore(test): v2",
                ],
                cwd=fake_repo,
                env=git_env,
                check=True,
            )
            sha2 = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=fake_repo, text=True).strip()

            fake_cargo_bin = Path(tmp) / "cargo-bin"
            fake_cargo_bin.mkdir()
            build_log = Path(tmp) / "cargo-calls.log"
            fake_cargo = fake_cargo_bin / "cargo"
            fake_cargo.write_text(
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                'if [[ "${1:-}" == "--version" ]]; then echo "cargo 1.80.0-test"; exit 0; fi\n'
                'if [[ "${FAKE_CARGO_FAIL:-0}" == "1" ]]; then echo "boom" >&2; exit 1; fi\n'
                f'echo "$*" >> "{build_log}"\n'
                "mkdir -p target/release\n"
                'printf "#!/usr/bin/env bash\\nexit 0\\n" > target/release/dummy_bin\n'
                "chmod +x target/release/dummy_bin\n",
                encoding="utf-8",
                newline="\n",
            )
            fake_cargo.chmod(0o755)
            summary3 = Path(tmp) / "step-summary-3.md"
            env3 = dict(
                os.environ,
                PATH=f"{fake_cargo_bin}:{os.environ.get('PATH', '')}",
                GITHUB_STEP_SUMMARY=str(summary3),
            )
            checkout_dir = Path(tmp) / "checkout"
            base_cmd = [
                bash_bin,
                str(self.builder),
                "--name", "dummy",
                "--repo", f"file://{fake_repo}",
                "--dir", str(checkout_dir),
                "--binary", "target/release/dummy_bin",
                "--kind", "cargo",
            ]
            # Build at sha1 (not HEAD sha2!)
            r1 = subprocess.run([*base_cmd, "--commit", sha1], env=env3, capture_output=True, text=True)
            self.assertEqual(r1.returncode, 0, r1.stderr)
            self.assertIn("(built)", r1.stdout)
            self.assertEqual(
                subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout_dir, text=True).strip(),
                sha1,
            )
            self.assertIn("--locked", build_log.read_text(encoding="utf-8"))

            # Second call at sha1 hits cache without invoking cargo build again.
            r2 = subprocess.run([*base_cmd, "--commit", sha1], env=env3, capture_output=True, text=True)
            self.assertEqual(r2.returncode, 0, r2.stderr)
            self.assertIn("(cached)", r2.stdout)
            self.assertEqual(len(build_log.read_text(encoding="utf-8").splitlines()), 1)

            # Untracked file in checkout invalidates cache and triggers clean rebuild.
            (checkout_dir / "injected.rs").write_text("// dirty\n", encoding="utf-8")
            r2b = subprocess.run([*base_cmd, "--commit", sha1], env=env3, capture_output=True, text=True)
            self.assertEqual(r2b.returncode, 0, r2b.stderr)
            self.assertIn("(built)", r2b.stdout)
            self.assertFalse((checkout_dir / "injected.rs").exists())
            self.assertEqual(len(build_log.read_text(encoding="utf-8").splitlines()), 2)

            # Bumping pin to sha2 invalidates cache and rebuilds at sha2.
            r3 = subprocess.run([*base_cmd, "--commit", sha2], env=env3, capture_output=True, text=True)
            self.assertEqual(r3.returncode, 0, r3.stderr)
            self.assertIn("(built)", r3.stdout)
            self.assertEqual(
                subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout_dir, text=True).strip(),
                sha2,
            )
            self.assertEqual(len(build_log.read_text(encoding="utf-8").splitlines()), 3)

            # Build failure exits non-zero and writes a visible step summary.
            env_fail = dict(env3, FAKE_CARGO_FAIL="1")
            r4 = subprocess.run([*base_cmd, "--commit", sha1], env=env_fail, capture_output=True, text=True)
            self.assertNotEqual(r4.returncode, 0)
            self.assertIn("cargo build --release --locked failed", r4.stderr)
            self.assertIn("cargo build --release --locked failed", summary3.read_text(encoding="utf-8"))


class AggregateExternalCheckTests(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.root = Path(self.stack.enter_context(tempfile.TemporaryDirectory()))
        self.binary = self.root / "exporter"
        self.binary.touch()
        self.absent = self.root / "missing"
        self.paths = {"BuiltA": self.binary, "BuiltB": self.binary, "Optional": self.absent}
        for name, value in {
            "MODULES": list(self.paths),
            "ARENA_DIR": self.root,
            "OUT_DIR": self.root,
            "olean_path": self.paths.get,
            "module_importable": lambda _: True,
            "find_kernel": lambda _: "kernel",
            "find_nanoda": lambda _: None,
            "find_sokonanoda": lambda _: None,
        }.items():
            self.stack.enter_context(patch.object(external, name, value))
        self.stack.enter_context(patch.object(external.shutil, "which", return_value="lake"))

    def _run_agg(self, *args, runner, inspect_result="default"):
        stdout = io.StringIO()
        stderr = io.StringIO()
        if inspect_result == "default":
            def fake_inspect(mods, *, timeout=3600):
                return {
                    "expected_theorems": {m: {f"{m}.thm1": "thm"} for m in mods},
                    "colliding_modules": set(),
                    "collisions": {},
                }
        elif callable(inspect_result):
            fake_inspect = inspect_result
        else:
            fake_inspect = lambda mods, *, timeout=3600: inspect_result
        with patch.object(external, "run", runner), \
             patch.object(external, "inspect_module_constants", side_effect=fake_inspect), \
             patch.object(sys, "argv", ["external_check.py", "--exporter", str(self.binary), "--aggregate", *args]), \
             redirect_stdout(stdout), redirect_stderr(stderr):
            rc = external.main()
        return rc, stdout.getvalue(), stderr.getvalue()

    def test_aggregate_single_export_covers_all_built_modules(self):
        calls = []

        def runner(cmd, **kwargs):
            calls.append((cmd, kwargs.get("env")))
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "timing.json"
        summary_md = self.root / "reports" / "summary.md"
        rc, stdout, _ = self._run_agg(
            "--require-module", "BuiltA",
            "--require-module", "BuiltB",
            "--timing-json", str(timing_json),
            "--summary-md", str(summary_md),
            runner=runner,
        )
        self.assertEqual(rc, 0)
        self.assertIn(f"PASS {external.AGGREGATE_MODULE} (covers 2 modules)", stdout)
        self.assertIn("PASS BuiltA", stdout)
        self.assertIn("PASS BuiltB", stdout)

        lc_calls = [c for c, _ in calls if len(c) >= 3 and c[2] == "leanchecker"]
        compile_calls = [c for c, _ in calls if len(c) >= 3 and c[2] == "lean"]
        export_calls = [c for c, _ in calls if str(self.binary) in c]
        kernel_calls = [c for c, _ in calls if c[0] == "kernel"]
        self.assertEqual([c[-1] for c in lc_calls], ["BuiltA", "BuiltB"])
        self.assertEqual(len(compile_calls), 1)
        self.assertEqual(len(export_calls), 1)
        self.assertEqual(export_calls[0][-1], external.AGGREGATE_MODULE)
        self.assertEqual(len(kernel_calls), 1)

        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertTrue(data["complete"])
        self.assertEqual(data["aggregate"]["status"], "pass")
        self.assertEqual(data["aggregate"]["covered_modules"], ["BuiltA", "BuiltB"])
        self.assertEqual(data["aggregate"]["export_bytes"], len(AGG_AB_NDJSON))
        self.assertEqual(
            data["summary"],
            {"passed": 2, "skipped": 1, "failed": 0, "failure_messages": 0},
        )
        self.assertIn("### Aggregated Closure Check", summary_md.read_text(encoding="utf-8"))

    def test_aggregate_falls_back_to_per_module_to_isolate_rejection(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            if cmd[0] == "kernel":
                p = Path(cmd[1]).name
                if p == f"{external.AGGREGATE_MODULE}.export" or p == "BuiltB.export":
                    return subprocess.CompletedProcess(cmd, 1, b"", b"")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "fallback.json"
        rc, stdout, stderr = self._run_agg("--timing-json", str(timing_json), runner=runner)
        self.assertEqual(rc, 1)
        self.assertIn("AGGREGATE FALLBACK:", stdout)
        self.assertIn("PASS BuiltA", stdout)
        self.assertIn("BuiltB: kernel verdict=reject", stderr)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(data["aggregate"]["status"], "fallback")
        self.assertEqual(
            data["summary"],
            {"passed": 1, "skipped": 1, "failed": 1, "failure_messages": 1},
        )

    def test_aggregate_falls_back_cleanly_on_compile_failure(self):
        def runner(cmd, **kwargs):
            if len(cmd) >= 3 and cmd[2] == "lean":
                return subprocess.CompletedProcess(cmd, 1, b"", b"compile failed")
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, stdout, _ = self._run_agg("--require-module", "BuiltA", "--require-module", "BuiltB", runner=runner)
        self.assertEqual(rc, 0)
        self.assertIn("AGGREGATE FALLBACK:", stdout)
        self.assertIn("PASS BuiltA", stdout)
        self.assertIn("PASS BuiltB", stdout)

    def test_aggregate_excludes_leanchecker_rejected_module(self):
        def runner(cmd, **kwargs):
            if len(cmd) >= 4 and cmd[2] == "leanchecker" and cmd[3] == "BuiltB":
                return subprocess.CompletedProcess(cmd, 1, b"", b"bad olean")
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, stdout, stderr = self._run_agg(runner=runner)
        self.assertEqual(rc, 1)
        self.assertIn("PASS BuiltA", stdout)
        self.assertIn("BuiltB: leanchecker rejected", stderr)

    def test_aggregate_keep_exports_publishes_only_on_success(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, _, _ = self._run_agg("--keep-exports", runner=runner)
        self.assertEqual(rc, 0)
        kept = self.root / f"{external.AGGREGATE_MODULE}.export"
        self.assertTrue(kept.is_file())
        self.assertEqual(kept.read_bytes(), AGG_AB_NDJSON)

    def test_failed_module_count_deduplicates_multiple_diagnostics(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            if cmd[0] == "kernel":
                p = Path(cmd[1]).name
                if p in (f"{external.AGGREGATE_MODULE}.export", "BuiltB.export"):
                    return subprocess.CompletedProcess(cmd, 1, b"", b"")
            if cmd[0] == "soko":
                stdin_fh = kwargs.get("stdin")
                p = Path(stdin_fh.name).name if stdin_fh is not None else ""
                if p in (f"{external.AGGREGATE_MODULE}.export", "BuiltB.export"):
                    return subprocess.CompletedProcess(cmd, 1, b"", b"")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "dedup-fail.json"
        with patch.object(external, "find_sokonanoda", lambda _: "soko"):
            rc, stdout, stderr = self._run_agg(
                "--require-module", "BuiltB",
                "--timing-json", str(timing_json),
                runner=runner,
            )
        self.assertEqual(rc, 1)
        self.assertIn("1 failed, 3 diagnostics", stdout)
        self.assertIn("BuiltB: kernel verdict=reject", stderr)
        self.assertIn("BuiltB: sokonanoda verdict=reject", stderr)
        self.assertIn("BuiltB: missing required external pass", stderr)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(
            data["summary"],
            {"passed": 1, "skipped": 1, "failed": 1, "failure_messages": 3},
        )

    def test_fallback_module_total_includes_prechecked_probe_and_leanchecker(self):
        now = [100.0]

        def fake_monotonic():
            return now[0]

        def fake_importable(_mod):
            now[0] += 1.5
            return True

        def runner(cmd, **kwargs):
            if len(cmd) >= 3 and cmd[2] == "leanchecker":
                now[0] += 4.0
                return subprocess.CompletedProcess(cmd, 0, b"", b"")
            if len(cmd) >= 3 and cmd[2] == "lean":
                now[0] += 0.5
                return subprocess.CompletedProcess(cmd, 1, b"", b"compile fail")
            if "stdout" in kwargs:
                now[0] += 2.0
                kwargs["stdout"].write(AGG_AB_NDJSON)
                if cmd[-1] == "BuiltB":
                    return subprocess.CompletedProcess(cmd, 1, b"", b"export fail")
                return subprocess.CompletedProcess(cmd, 0, b"", b"")
            if cmd[0] == "kernel":
                now[0] += 1.0
                return subprocess.CompletedProcess(cmd, 0, b"", b"")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "totals.json"
        with patch.object(external.time, "monotonic", side_effect=fake_monotonic), \
             patch.object(external, "module_importable", side_effect=fake_importable):
            rc, _, _ = self._run_agg("--timing-json", str(timing_json), runner=runner)
        self.assertEqual(rc, 1)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        by_mod = {m["module"]: m for m in data["modules"]}
        # BuiltA passed in fallback: probe(1.5) + lc(4.0) + export(2.0) + kernel(1.0) = 8.5s
        self.assertAlmostEqual(by_mod["BuiltA"]["import_probe_s"], 1.5, places=2)
        self.assertAlmostEqual(by_mod["BuiltA"]["leanchecker_s"], 4.0, places=2)
        self.assertAlmostEqual(by_mod["BuiltA"]["total_s"], 8.5, places=2)
        self.assertGreaterEqual(by_mod["BuiltA"]["total_s"], by_mod["BuiltA"]["leanchecker_s"])
        # BuiltB hit early return on export fail: probe(1.5) + lc(4.0) + export(2.0) = 7.5s
        self.assertEqual(by_mod["BuiltB"]["status"], "fail")
        self.assertAlmostEqual(by_mod["BuiltB"]["total_s"], 7.5, places=2)
        self.assertGreaterEqual(by_mod["BuiltB"]["total_s"], by_mod["BuiltB"]["leanchecker_s"])

    def test_aggregate_and_fallback_respect_remaining_step_budget(self):
        now = [0.0]
        seen_timeouts = []

        def fake_monotonic():
            return now[0]

        def runner(cmd, **kwargs):
            seen_timeouts.append((cmd[0], cmd[-1], kwargs.get("timeout")))
            if len(cmd) >= 3 and cmd[2] == "leanchecker":
                now[0] += 5.0
                return subprocess.CompletedProcess(cmd, 0, b"", b"")
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
                now[0] += 10.0
                return subprocess.CompletedProcess(cmd, 0, b"", b"")
            if cmd[0] == "kernel":
                # Simulate aggregate checker consuming almost all remaining budget and timing out.
                now[0] = 250.0
                raise subprocess.TimeoutExpired(cmd, kwargs.get("timeout", 3600))
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "budget.json"
        with patch.object(external.time, "monotonic", side_effect=fake_monotonic):
            rc, stdout, stderr = self._run_agg(
                "--step-budget-seconds", "300",
                "--timing-json", str(timing_json),
                runner=runner,
            )
        self.assertEqual(rc, 1)
        # Aggregate calls should have received timeouts bounded by 300 - 60 - elapsed (< 240s)
        kernel_timeouts = [t for c0, _, t in seen_timeouts if c0 == "kernel"]
        self.assertEqual(len(kernel_timeouts), 1)
        self.assertIsNotNone(kernel_timeouts[0])
        self.assertLessEqual(kernel_timeouts[0], 240)
        # Only leanchecker ran on BuiltA/BuiltB; no per-module export started after budget exhaustion
        export_cmds = [cmd_end for c0, cmd_end, _ in seen_timeouts if cmd_end in ("BuiltA", "BuiltB")]
        self.assertEqual(len(export_cmds), 2)
        self.assertIn("BUDGET STOP:", stdout)
        self.assertIn("incomplete verification", stderr)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(data["summary"]["failed"], 2)
        self.assertEqual(data["summary"]["passed"], 0)

    def test_timing_json_checkpointed_before_long_phases_and_marked_complete_at_end(self):
        timing_json = self.root / "reports" / "checkpoint.json"
        summary_md = self.root / "reports" / "checkpoint.md"
        observed_checkpoints = []

        def runner(cmd, **kwargs):
            if cmd[0] == "kernel":
                self.assertTrue(timing_json.is_file(), "timing.json must exist before checker finishes")
                snap = json.loads(timing_json.read_text(encoding="utf-8"))
                observed_checkpoints.append((snap.get("complete"), snap.get("phase"), snap.get("exit_code")))
                self.assertFalse(summary_md.exists(), "summary_md must not be appended during checkpoints")
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, _, _ = self._run_agg(
            "--timing-json", str(timing_json),
            "--summary-md", str(summary_md),
            runner=runner,
        )
        self.assertEqual(rc, 0)
        self.assertEqual(observed_checkpoints, [(False, "aggregate", None)])
        final = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertTrue(final["complete"])
        self.assertEqual(final["phase"], "done")
        self.assertEqual(final["exit_code"], 0)
        md = summary_md.read_text(encoding="utf-8")
        self.assertEqual(md.count("## External Kernel Check Timing"), 1)

    def test_aggregate_isolates_shared_constant_collision_in_both_import_orders(self):
        """Regression test for P1 (Lean Environment.subsumesInfo collision masking):
        BadMod and GoodMod both declare Shared.foo. Regardless of import order,
        both must be isolated to per-module checks so BadMod is rejected."""
        for order in (["BadMod", "GoodMod", "Clean1", "Clean2"], ["GoodMod", "BadMod", "Clean1", "Clean2"]):
            with self.subTest(order=order):
                paths = {m: self.binary for m in order}
                exported_targets = []

                def runner(cmd, **kwargs):
                    if "stdout" in kwargs:
                        target = cmd[-1]
                        exported_targets.append(target)
                        if target == external.AGGREGATE_MODULE:
                            kwargs["stdout"].write(_make_ndjson("Clean1.thm1", "Clean2.thm1"))
                        elif target == "BadMod":
                            kwargs["stdout"].write(_make_ndjson("Shared.foo", "BadOnly.uses"))
                        elif target == "GoodMod":
                            kwargs["stdout"].write(_make_ndjson("Shared.foo"))
                        else:
                            kwargs["stdout"].write(_make_ndjson(f"{target}.thm1"))
                        return subprocess.CompletedProcess(cmd, 0, b"", b"")
                    if cmd[0] == "kernel":
                        # Per-module BadMod is rejected; aggregate (Clean1+Clean2) and GoodMod pass.
                        if Path(cmd[1]).name == "BadMod.export":
                            return subprocess.CompletedProcess(cmd, 1, b"", b"")
                        return subprocess.CompletedProcess(cmd, 0, b"", b"")
                    return subprocess.CompletedProcess(cmd, 0, b"", b"")

                def fake_inspect(mods, *, timeout=3600):
                    return {
                        "expected_theorems": {
                            "BadMod": {"Shared.foo": "thm", "BadOnly.uses": "thm"},
                            "GoodMod": {"Shared.foo": "thm"},
                            "Clean1": {"Clean1.thm1": "thm"},
                            "Clean2": {"Clean2.thm1": "thm"},
                        },
                        "colliding_modules": {"BadMod", "GoodMod"},
                        "collisions": {"Shared.foo": ["BadMod", "GoodMod"]},
                    }

                with patch.object(external, "MODULES", order), \
                     patch.object(external, "olean_path", paths.get):
                    rc, stdout, stderr = self._run_agg(runner=runner, inspect_result=fake_inspect)

                self.assertEqual(rc, 1)
                self.assertIn("AGGREGATE COLLISION:", stdout)
                self.assertIn("BadMod: kernel verdict=reject", stderr)
                self.assertIn("PASS GoodMod", stdout)
                self.assertIn(f"PASS {external.AGGREGATE_MODULE} (covers 2 modules)", stdout)
                # Colliding modules ran individually; clean pair ran via aggregate.
                self.assertIn("BadMod", exported_targets)
                self.assertIn("GoodMod", exported_targets)
                self.assertIn(external.AGGREGATE_MODULE, exported_targets)

    def test_aggregate_fails_closed_when_constant_inspection_fails(self):
        exported = []

        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                exported.append(cmd[-1])
                kwargs["stdout"].write(_make_ndjson(f"{cmd[-1]}.thm1"))
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, stdout, stderr = self._run_agg(runner=runner, inspect_result=None)
        self.assertEqual(rc, 1)
        self.assertIn("AGGREGATE FALLBACK:", stdout)
        self.assertIn("export missing required constant manifest", stderr)
        self.assertNotIn(external.AGGREGATE_MODULE, exported)
        self.assertEqual(exported, ["BuiltA", "BuiltB"])

    def test_empty_and_incomplete_exports_rejected_even_when_checkers_return_zero(self):
        """Regression test for P2: nanoda/kernel return rc=0 on 0-byte exports;
        both empty and theorem-missing exports must fail."""
        def empty_runner(cmd, **kwargs):
            # Writes 0 bytes to export; kernel returns rc=0 (simulating real nanoda/kernel).
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        # 1. Aggregate mode rejects 0-byte export (both aggregate and per-module fallback fail).
        rc_agg, _, stderr_agg = self._run_agg(runner=empty_runner)
        self.assertEqual(rc_agg, 1)
        self.assertIn("export file is empty (0 bytes)", stderr_agg)

        # 2. Per-module mode rejects 0-byte export.
        stdout_pm = io.StringIO()
        stderr_pm = io.StringIO()
        with patch.object(external, "run", empty_runner), \
             patch.object(sys, "argv", ["external_check.py", "--exporter", str(self.binary)]), \
             redirect_stdout(stdout_pm), redirect_stderr(stderr_pm):
            rc_pm = external.main()
        self.assertEqual(rc_pm, 1)
        self.assertIn("export file is empty (0 bytes)", stderr_pm.getvalue())

        # 3. Non-empty export missing BuiltB's expected theorem must be rejected.
        def missing_thm_runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(_make_ndjson("BuiltA.thm1"))  # missing BuiltB.thm1
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc_miss, _, stderr_miss = self._run_agg(runner=missing_thm_runner)
        self.assertEqual(rc_miss, 1)
        self.assertIn("BuiltB: export missing 1 expected theorem/axiom(s): BuiltB.thm1", stderr_miss)

    def test_verify_export_contents_handles_inductive_and_numeric_names(self):
        exp = self.root / "rich.export"
        lines = [
            json.dumps({"in": 1, "str": {"pre": 0, "str": "Foo"}}),
            json.dumps({"in": 2, "num": {"pre": 1, "i": 0}}),
            json.dumps({"in": 3, "str": {"pre": 2, "str": "bar"}}),
            json.dumps({"in": 4, "str": {"pre": 1, "str": "MyInd"}}),
            json.dumps({"in": 5, "str": {"pre": 4, "str": "mk"}}),
            json.dumps({"axiom": {"name": 3, "levelParams": [], "type": 0, "isUnsafe": False}}),
            json.dumps({"inductive": {"types": [{"name": 4}], "ctors": [{"name": 5}], "recs": []}}),
        ]
        exp.write_text("\n".join(lines) + "\n", encoding="utf-8")
        self.assertIsNone(external.verify_export_contents(exp, {"Foo.0.bar": "axiom"}))
        self.assertIsNone(external.verify_export_contents(exp, {"Foo.0.bar", "Foo.MyInd", "Foo.MyInd.mk"}))
        err = external.verify_export_contents(exp, {"Foo.0.bar": "axiom", "Foo.Missing": "thm"})
        self.assertIsNotNone(err)
        self.assertIn("Foo.Missing", err)

    def test_verify_export_contents_rejects_axiom_substituting_for_expected_theorem(self):
        """Regression test for pi R3 P1: a synthetic axiom with the same name as an
        expected theorem must be rejected by verify_export_contents and aggregate mode."""
        exp = self.root / "axiom-spoof.export"
        axiom_only = (
            json.dumps({"in": 1, "str": {"pre": 0, "str": "BuiltB"}}) + "\n"
            + json.dumps({"in": 2, "str": {"pre": 1, "str": "thm1"}}) + "\n"
            + json.dumps({"axiom": {"name": 2, "levelParams": [], "type": 0, "isUnsafe": False}}) + "\n"
        ).encode("utf-8")
        exp.write_bytes(axiom_only)

        # Direct validator check: axiom Foo alone fails when thm Foo is expected.
        err = external.verify_export_contents(exp, {"BuiltB.thm1": "thm"})
        self.assertIsNotNone(err)
        self.assertIn("export declaration kind mismatch", err)
        self.assertIn("BuiltB.thm1 (expected thm, got axiom)", err)
        # Matching kind succeeds, while inverse kind mismatch (thm vs axiom) also fails.
        self.assertIsNone(external.verify_export_contents(exp, {"BuiltB.thm1": "axiom"}))

        thm_only = self.root / "thm-only.export"
        thm_only.write_bytes(_make_ndjson("BuiltB.thm1"))
        self.assertIsNone(external.verify_export_contents(thm_only, {"BuiltB.thm1": "thm"}))
        inv_err = external.verify_export_contents(thm_only, {"BuiltB.thm1": "axiom"})
        self.assertIsNotNone(inv_err)
        self.assertIn("BuiltB.thm1 (expected axiom, got thm)", inv_err)

        # End-to-end aggregate check: even if checkers exit 0, an export replacing
        # BuiltB.thm1 (expected thm) with an axiom fails both aggregate and fallback.
        agg_spoof = _make_ndjson("BuiltA.thm1") + (
            json.dumps({"in": 90, "str": {"pre": 0, "str": "BuiltB"}}) + "\n"
            + json.dumps({"in": 91, "str": {"pre": 90, "str": "thm1"}}) + "\n"
            + json.dumps({"axiom": {"name": 91, "levelParams": [], "type": 0, "isUnsafe": False}}) + "\n"
        ).encode("utf-8")

        def spoof_runner(cmd, **kwargs):
            if "stdout" in kwargs:
                target = cmd[-1]
                if target == external.AGGREGATE_MODULE:
                    kwargs["stdout"].write(agg_spoof)
                elif target == "BuiltB":
                    kwargs["stdout"].write(axiom_only)
                else:
                    kwargs["stdout"].write(_make_ndjson(f"{target}.thm1"))
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, stdout, stderr = self._run_agg(runner=spoof_runner)
        self.assertEqual(rc, 1)
        self.assertIn("AGGREGATE FALLBACK:", stdout)
        self.assertIn("PASS BuiltA", stdout)
        self.assertIn("BuiltB: export declaration kind mismatch", stderr)

    def test_verify_export_contents_fails_closed_on_missing_or_empty_manifest(self):
        exp = self.root / "init-only.export"
        exp.write_bytes(_make_ndjson("Init.foo"))
        self.assertIsNotNone(external.verify_export_contents(exp, None, require_expected=True))
        self.assertIn("missing required constant manifest", external.verify_export_contents(exp, None, require_expected=True))
        self.assertIn("manifest is empty", external.verify_export_contents(exp, {}))
        self.assertIn("manifest is empty", external.verify_export_contents(exp, set()))

    def test_verify_export_contents_rejects_malformed_line_over_1mib(self):
        exp = self.root / "large-corrupt.export"
        filler = (json.dumps({"expr": "x" * 100}) + "\n").encode("utf-8") * 10_000
        payload = _make_ndjson("BuiltA.thm1") + filler + b"{not-json\n"
        self.assertGreater(len(payload), 1024 * 1024)
        exp.write_bytes(payload)
        err = external.verify_export_contents(exp, {"BuiltA.thm1": "thm"})
        self.assertIsNotNone(err)
        self.assertIn("invalid lean4export NDJSON", err)

    def test_verify_export_contents_rejects_dual_axiom_and_theorem_declaration(self):
        exp = self.root / "dual.export"
        dual = (
            json.dumps({"in": 1, "str": {"pre": 0, "str": "BuiltA"}}) + "\n"
            + json.dumps({"in": 2, "str": {"pre": 1, "str": "thm1"}}) + "\n"
            + json.dumps({"axiom": {"name": 2, "levelParams": [], "type": 0, "isUnsafe": False}}) + "\n"
            + json.dumps({"thm": {"name": 2, "levelParams": [], "type": 0, "value": 0}}) + "\n"
        ).encode("utf-8")
        exp.write_bytes(dual)
        err = external.verify_export_contents(exp, {"BuiltA.thm1": "thm"})
        self.assertIsNotNone(err)
        self.assertIn("axiom/thm", err)

    def test_aggregate_singleton_fails_closed_when_inspect_returns_none(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(_make_ndjson("Init.foo"))
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        with patch.object(external, "MODULES", ["BuiltA"]):
            rc, _, stderr = self._run_agg(runner=runner, inspect_result=None)
        self.assertEqual(rc, 1)
        self.assertIn("export missing required constant manifest", stderr)

    def test_aggregate_total_s_includes_inspect_s_and_summary_lists_skipped(self):
        now = [10.0]

        def fake_monotonic():
            return now[0]

        def slow_inspect(mods, *, timeout=3600):
            now[0] += 5.0
            return {
                "expected_theorems": {m: {f"{m}.thm1": "thm"} for m in mods},
                "colliding_modules": set(),
                "collisions": {},
            }

        def runner(cmd, **kwargs):
            now[0] += 1.0
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "insp-total.json"
        summary_md = self.root / "reports" / "insp-total.md"
        with patch.object(external.time, "monotonic", side_effect=fake_monotonic):
            rc, _, _ = self._run_agg(
                "--timing-json", str(timing_json),
                "--summary-md", str(summary_md),
                runner=runner,
                inspect_result=slow_inspect,
            )
        self.assertEqual(rc, 0)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertAlmostEqual(data["aggregate"]["inspect_s"], 5.0, places=2)
        self.assertGreaterEqual(data["aggregate"]["total_s"], 8.0)
        md = summary_md.read_text(encoding="utf-8")
        self.assertIn("1 listed module(s) skipped", md)
        self.assertIn("`Optional`", md)

    def test_aggregate_discovery_and_initial_leanchecker_respect_step_budget(self):
        now = [0.0]
        probe_timeouts = []
        lc_timeouts = []

        def fake_monotonic():
            return now[0]

        def fake_importable(mod, timeout=3600):
            probe_timeouts.append((mod, timeout))
            now[0] += 10.0
            return True

        def runner(cmd, **kwargs):
            if len(cmd) >= 3 and cmd[2] == "leanchecker":
                lc_timeouts.append((cmd[-1], kwargs.get("timeout")))
                # Consume remaining budget on BuiltA so BuiltB never starts leanchecker.
                now[0] = 250.0
                return subprocess.CompletedProcess(cmd, 0, b"", b"")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "disc-budget.json"
        with patch.object(external.time, "monotonic", side_effect=fake_monotonic), \
             patch.object(external, "module_importable", side_effect=fake_importable):
            rc, stdout, stderr = self._run_agg(
                "--step-budget-seconds", "300",
                "--timing-json", str(timing_json),
                runner=runner,
            )
        self.assertEqual(rc, 1)
        self.assertEqual(len(probe_timeouts), 2)
        self.assertTrue(all(t <= 240 for _, t in probe_timeouts))
        self.assertEqual(len(lc_timeouts), 1)
        self.assertLessEqual(lc_timeouts[0][1], 220)
        self.assertIn("BUDGET STOP: aggregate leanchecker halted", stdout)
        self.assertIn("incomplete verification", stderr)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        self.assertEqual(data["summary"]["failed"], 2)
        self.assertEqual(data["summary"]["passed"], 0)

    def test_verify_export_contents_accepts_leading_whitespace_small_and_large(self):
        """Regression test for codex / CodeRabbit finding: leading whitespace or
        spaced keys in valid NDJSON must not be skipped at small or >1 MiB sizes."""
        spaced_lines = [
            '  {"in": 1, "str": {"pre": 0, "str": "Foo"}}',
            '  {"in": 2, "num": {"pre": 1, "i": 0}}',
            '  {"in": 3, "str": {"pre": 2, "str": "bar"}}',
            '  {"in": 4, "str": {"pre": 1, "str": "MyInd"}}',
            '  {"in": 5, "str": {"pre": 4, "str": "mk"}}',
            '  {"thm" : {"name": 3, "levelParams": [], "type": 0, "value": 0}}',
            '  {"inductive": {"types": [{"name": 4}], "ctors": [{"name": 5}], "recs": []}}',
        ]
        small_payload = ("\n".join(spaced_lines) + "\n").encode("utf-8")
        small_exp = self.root / "spaced-small.export"
        small_exp.write_bytes(small_payload)
        self.assertIsNone(external.verify_export_contents(small_exp, {"Foo.0.bar": "thm"}))
        self.assertIsNone(
            external.verify_export_contents(small_exp, {"Foo.0.bar", "Foo.MyInd", "Foo.MyInd.mk"})
        )

        filler = (json.dumps({"expr": "x" * 100}) + "\n").encode("utf-8") * 10_000
        large_payload = filler + small_payload
        self.assertGreater(len(large_payload), 1024 * 1024)
        large_exp = self.root / "spaced-large.export"
        large_exp.write_bytes(large_payload)
        self.assertIsNone(external.verify_export_contents(large_exp, {"Foo.0.bar": "thm"}))
        self.assertIsNone(
            external.verify_export_contents(large_exp, {"Foo.0.bar", "Foo.MyInd", "Foo.MyInd.mk"})
        )
        miss = external.verify_export_contents(
            large_exp, {"Foo.0.bar": "thm", "Foo.Missing": "axiom"}
        )
        self.assertIsNotNone(miss)
        self.assertIn("Foo.Missing", miss)

    def test_inspect_module_constants_parser_kinds_collisions_and_fail_closed(self):
        """Direct parser tests for inspect_module_constants without mocking it away."""
        good_out = "\n".join([
            "TARGET_OK\tModA\t12",
            "TARGET_OK\tModB\t8",
            "EXPORTED\tModA\tthm\tModA.t1",
            "EXPORTED\tModA\tthm\tDepMod.helper_thm",
            "EXPORTED\tModA\taxiom\tModA.ax1",
            "EXPORTED\tModB\tthm\tModB.t2",
            "EXPORTED\tModB\tignored_kind\tModB.x",
            "COLLISION\tShared.c\tModA,ModB\tDepA,DepB",
            "INSPECT_OK",
        ]).encode("utf-8")

        with patch.object(
            external,
            "run_module_command",
            return_value=subprocess.CompletedProcess(["lean"], 0, good_out, b""),
        ):
            parsed = external.inspect_module_constants(["ModA", "ModB"])
        self.assertIsNotNone(parsed)
        self.assertEqual(
            parsed["expected_theorems"]["ModA"],
            {"ModA.t1": "thm", "DepMod.helper_thm": "thm", "ModA.ax1": "axiom"},
        )
        self.assertEqual(parsed["expected_theorems"]["ModB"], {"ModB.t2": "thm"})
        self.assertEqual(parsed["colliding_modules"], {"ModA", "ModB"})
        self.assertEqual(parsed["collisions"], {"Shared.c": ["DepA", "DepB"]})

        # Missing INSPECT_OK -> fail closed (None)
        no_marker = b"TARGET_OK\tModA\t1\nEXPORTED\tModA\tthm\tModA.t1\n"
        with patch.object(
            external,
            "run_module_command",
            return_value=subprocess.CompletedProcess(["lean"], 0, no_marker, b""),
        ):
            self.assertIsNone(external.inspect_module_constants(["ModA"]))

        # Missing TARGET_OK for requested module -> fail closed (None)
        missing_target = b"TARGET_OK\tModA\t1\nINSPECT_OK\n"
        with patch.object(
            external,
            "run_module_command",
            return_value=subprocess.CompletedProcess(["lean"], 0, missing_target, b""),
        ):
            self.assertIsNone(external.inspect_module_constants(["ModA", "ModB"]))

        # Nonzero exit -> fail closed (None)
        with patch.object(
            external,
            "run_module_command",
            return_value=subprocess.CompletedProcess(["lean"], 1, good_out, b"err"),
        ):
            self.assertIsNone(external.inspect_module_constants(["ModA"]))

    def test_aggregate_compile_failure_records_sanitized_output_excerpt(self):
        def runner(cmd, **kwargs):
            if len(cmd) >= 3 and cmd[2] == "lean":
                return subprocess.CompletedProcess(
                    cmd, 1, b"", b"error: unknown `foo`\n  at line 2"
                )
            if "stdout" in kwargs:
                kwargs["stdout"].write(AGG_AB_NDJSON)
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        timing_json = self.root / "reports" / "compile-fail.json"
        summary_md = self.root / "reports" / "compile-fail.md"
        rc, _, _ = self._run_agg(
            "--timing-json", str(timing_json),
            "--summary-md", str(summary_md),
            runner=runner,
        )
        self.assertEqual(rc, 0)
        data = json.loads(timing_json.read_text(encoding="utf-8"))
        reason = data["aggregate"]["reason"]
        self.assertIn("lean -o exited 1", reason)
        self.assertIn("unknown 'foo' at line 2", reason)
        md = summary_md.read_text(encoding="utf-8")
        self.assertIn("Fallback reason: `lean -o exited 1: error: unknown 'foo' at line 2`", md)
        self.assertIn("no external verdict recorded in this job", md)

    def test_soundness_phase_respects_step_budget_and_fails_closed(self):
        bad_dir = self.root / "bad"
        good_dir = self.root / "good"
        bad_dir.mkdir(parents=True, exist_ok=True)
        good_dir.mkdir(parents=True, exist_ok=True)
        (bad_dir / "case1.ndjson").write_text("{}\n", encoding="utf-8")
        (bad_dir / "case2.ndjson").write_text("{}\n", encoding="utf-8")
        (good_dir / "ok1.ndjson").write_text("{}\n", encoding="utf-8")

        seen_timeouts = []
        calls = [0]

        def checker(_path, timeout):
            seen_timeouts.append(timeout)
            calls[0] += 1
            return 1

        def fake_timeout_fn(default):
            # Allow first case with capped timeout 42s, then exhaust budget.
            return 42 if calls[0] == 0 else None

        timings = {}
        out = io.StringIO()
        with redirect_stdout(out):
            rc = external.run_soundness(
                {"kernel": checker},
                self.root,
                per_test_timeout=300,
                timings=timings,
                timeout_fn=fake_timeout_fn,
            )
        self.assertEqual(rc, 1)
        self.assertEqual(seen_timeouts, [42])
        self.assertTrue(timings["budget_exhausted"])
        self.assertIn("BUDGET STOP: soundness suite halted", out.getvalue())

    def test_budget_stop_between_checkers_counts_only_started_attempts(self):
        (self.root / "bad").mkdir(exist_ok=True)
        (self.root / "bad" / "case.ndjson").touch()
        budget = iter([42, None])
        timings = {}
        with redirect_stdout(io.StringIO()):
            rc = external.run_soundness(
                {"first": lambda *_: 1, "second": lambda *_: self.fail("unstarted")},
                self.root, timings=timings, timeout_fn=lambda _: next(budget),
            )
        self.assertEqual(rc, 1)
        first, second = timings["checkers"]["first"], timings["checkers"]["second"]
        self.assertEqual((first["cases"], first["bad_cases"], first["bad_rejects"]), (1, 1, 1))
        self.assertEqual((second["cases"], second["bad_cases"], second["no_verdict"]), (0, 0, 0))
        md = external.render_timing_markdown({"soundness": timings})
        self.assertIn("Partial run", md)
        self.assertIn("`second` — No attempts", md)
        self.assertIn("Arena Soundness Suite (partial,", md)
        self.assertIn("| `second` | 0.0s | - | `-` | - |", md)
        self.assertNotIn("0/0", md)

    @unittest.skipUnless(shutil.which("lean"), "lean compiler required for live scanner test")
    def test_inspect_module_constants_live_lean_transitive_exports_and_collisions(self):
        """End-to-end test of _INSPECT_CONSTANTS_LEAN against real compiled .olean files:
        verifies transitive non-stdlib export collection, transitive collision detection
        in both import orders, and absence of false collisions on diamond imports."""
        # Invoke "lean" by basename rather than shutil.which("lean")'s uppercase
        # ".EXE" path on Windows so elan's argv[0] dispatch routes to lean.
        lean_bin = "lean"
        fixture_dir = self.root / "lean_fixture"
        fixture_dir.mkdir(parents=True, exist_ok=True)
        toolchain = external.ROOT / "lean-toolchain"
        if toolchain.is_file():
            shutil.copy2(toolchain, fixture_dir / "lean-toolchain")
        env = dict(os.environ)
        existing_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = (
            f"{fixture_dir}{os.pathsep}{existing_lp}" if existing_lp else str(fixture_dir)
        )

        sources = [
            ("CommonDep", "theorem common_ok : True := trivial\n"),
            (
                "DepA",
                "import CommonDep\n"
                "theorem depA_thm : True := trivial\n"
                "axiom depA_ax : Prop\n"
                "theorem shared_dup : True := trivial\n",
            ),
            (
                "DepB",
                "import CommonDep\n"
                "theorem depB_thm : True := trivial\n"
                "theorem shared_dup : True := trivial\n",
            ),
            ("ModA", "import DepA\ntheorem modA_thm : True := depA_thm\n"),
            ("ModB", "import DepB\ntheorem modB_thm : True := depB_thm\n"),
            ("ModC", "import CommonDep\ntheorem modC_thm : True := common_ok\n"),
        ]
        for mod_name, code in sources:
            src = fixture_dir / f"{mod_name}.lean"
            olean = fixture_dir / f"{mod_name}.olean"
            src.write_text(code, encoding="utf-8", newline="\n")
            proc = subprocess.run(
                [lean_bin, "-R", str(fixture_dir), "-o", str(olean), str(src)],
                cwd=fixture_dir,
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(proc.returncode, 0, f"failed to compile {mod_name}: {proc.stderr}")

        def direct_lean_runner(cmd, **kwargs):
            lean_idx = cmd.index("lean")
            return subprocess.run(
                [lean_bin, *cmd[lean_idx + 1 :]],
                cwd=fixture_dir,
                env=env,
                **kwargs,
            )

        with patch.object(external, "OUT_DIR", self.root / "out"), patch.object(
            external, "run_module_command", side_effect=direct_lean_runner
        ):
            for order in (["ModA", "ModB", "ModC"], ["ModB", "ModA", "ModC"]):
                parsed = external.inspect_module_constants(order, timeout=120)
                self.assertIsNotNone(parsed)
                self.assertEqual(parsed["colliding_modules"], {"ModA", "ModB"})
                self.assertIn("shared_dup", parsed["collisions"])
                self.assertEqual(set(parsed["collisions"]["shared_dup"]), {"DepA", "DepB"})
                self.assertEqual(
                    parsed["expected_theorems"]["ModA"].get("modA_thm"), "thm"
                )
                self.assertEqual(
                    parsed["expected_theorems"]["ModA"].get("depA_thm"), "thm"
                )
                self.assertEqual(
                    parsed["expected_theorems"]["ModA"].get("depA_ax"), "axiom"
                )
                self.assertEqual(
                    parsed["expected_theorems"]["ModA"].get("common_ok"), "thm"
                )
                self.assertEqual(
                    parsed["expected_theorems"]["ModC"].get("common_ok"), "thm"
                )

            diamond = external.inspect_module_constants(["ModA", "ModC"], timeout=120)
            self.assertIsNotNone(diamond)
            self.assertEqual(diamond["colliding_modules"], set())
            self.assertEqual(diamond["collisions"], {})


class CiTimingReportTests(unittest.TestCase):
    def setUp(self):
        self.sample_records = [
            {
                "run_id": 1001,
                "branch": "main",
                "event": "push",
                "job_conclusion": "success",
                "created_at": "2026-12-23T10:00:00Z",
                "job_minutes": 31.1,
                "step_minutes": 28.0,
            },
            {
                "run_id": 1002,
                "branch": "feat/wave1",
                "event": "pull_request",
                "job_conclusion": "success",
                "created_at": "2026-12-23T12:00:00Z",
                "job_minutes": 40.0,
                "step_minutes": 36.4,
            },
            {
                "run_id": 1003,
                "branch": "feat/wave4",
                "event": "pull_request",
                "job_conclusion": "success",
                "created_at": "2026-12-23T14:00:00Z",
                "job_minutes": 62.5,
                "step_minutes": 59.0,
            },
            {
                "run_id": 1004,
                "branch": "feat/cancelled",
                "event": "pull_request",
                "job_conclusion": "cancelled",
                "created_at": "2026-12-23T15:00:00Z",
                "job_minutes": 8.8,
                "step_minutes": 4.0,
            },
        ]

    def test_extract_run_record(self):
        run = {
            "id": 42,
            "name": "Lean Action CI",
            "event": "pull_request",
            "head_branch": "feat/test",
            "head_sha": "deadbeef",
            "conclusion": "success",
            "created_at": "2026-12-23T19:00:00Z",
            "html_url": "https://example.invalid/run/42",
        }
        jobs = [
            {
                "id": 99,
                "name": timing_report.DEFAULT_JOB,
                "conclusion": "success",
                "started_at": "2026-12-23T19:00:00Z",
                "completed_at": "2026-12-23T19:40:00Z",
                "steps": [
                    {
                        "name": timing_report.DEFAULT_STEP,
                        "started_at": "2026-12-23T19:03:00Z",
                        "completed_at": "2026-12-23T19:39:00Z",
                    }
                ],
            }
        ]
        rec = timing_report.extract_run_record(run, jobs)
        self.assertIsNotNone(rec)
        self.assertEqual(rec["job_minutes"], 40.0)
        self.assertEqual(rec["step_minutes"], 36.0)

    def test_percentile_and_summary(self):
        self.assertIsNone(timing_report.percentile([], 50))
        self.assertEqual(timing_report.percentile([10.0], 95), 10.0)
        summary = timing_report.summarize_records(
            self.sample_records,
            warn_min=60.0,
            step_budget_min=75.0,
            job_budget_min=90.0,
        )
        self.assertEqual(summary["counts"], {"total_records": 4, "successful": 3, "non_success": 1})
        self.assertEqual(summary["job_minutes"]["min"], 31.1)
        self.assertEqual(summary["job_minutes"]["p50"], 40.0)
        self.assertEqual(summary["job_minutes"]["max"], 62.5)
        self.assertEqual(summary["headroom_minutes"]["job_vs_max"], 27.5)
        self.assertEqual(summary["headroom_minutes"]["step_vs_max"], 16.0)
        self.assertEqual(len(summary["warnings"]), 1)
        self.assertEqual(summary["warnings"][0]["run_id"], 1003)

    def test_cli_offline_modes_and_jsonl_dedup(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture = root / "runs.json"
            fixture.write_text(json.dumps(self.sample_records), encoding="utf-8")
            jsonl = root / "history.jsonl"

            out_md = io.StringIO()
            with redirect_stdout(out_md):
                rc = timing_report.main([
                    "--input-json", str(fixture),
                    "--write-jsonl", str(jsonl),
                    "--format", "markdown",
                ])
            self.assertEqual(rc, 0)
            self.assertIn("## Leanchecker CI Duration Trend", out_md.getvalue())
            self.assertIn("Threshold alert", out_md.getvalue())
            self.assertEqual(len(jsonl.read_text(encoding="utf-8").splitlines()), 4)

            # Re-running with overlapping records deduplicates by run_id
            out_json = io.StringIO()
            with redirect_stdout(out_json):
                rc_warn = timing_report.main([
                    "--input-json", str(fixture),
                    "--write-jsonl", str(jsonl),
                    "--format", "json",
                    "--fail-on-warn",
                ])
            self.assertEqual(rc_warn, 2)
            self.assertEqual(len(jsonl.read_text(encoding="utf-8").splitlines()), 4)
            parsed = json.loads(out_json.getvalue())
            self.assertEqual(parsed["schema"], timing_report.SCHEMA)

    def test_render_markdown_escapes_pipe_in_branch_and_preserves_fallback(self):
        records = [
            {
                "run_id": 2001,
                "branch": "feat/a|b",
                "event": "pull_request",
                "job_conclusion": "success",
                "created_at": "2026-12-23T16:00:00Z",
                "job_minutes": 12.0,
                "step_minutes": 9.0,
            },
            {
                "run_id": 2002,
                "branch": None,
                "event": "push",
                "job_conclusion": "success",
                "created_at": "2026-12-23T17:00:00Z",
                "job_minutes": 13.0,
                "step_minutes": 10.0,
            },
        ]
        summary = timing_report.summarize_records(records)
        md = timing_report.render_markdown(summary)
        self.assertIn(r"`feat/a\|b`", md)
        self.assertIn("| `2001` | success | 12.0m | 9.0m | pull_request | `feat/a\\|b` | 2026-12-23T16:00:00Z |", md)
        self.assertIn("| `2002` | success | 13.0m | 10.0m | push | `-` | 2026-12-23T17:00:00Z |", md)


if __name__ == "__main__":
    unittest.main()
