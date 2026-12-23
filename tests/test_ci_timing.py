import io
import json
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
                kwargs["stdout"].write(b"export-bytes")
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
        self.assertEqual(data["soundness"]["checkers"]["kernel"]["cases"], 2)

        by_mod = {m["module"]: m for m in data["modules"]}
        self.assertEqual(by_mod["Built"]["status"], "pass")
        self.assertEqual(by_mod["Built"]["export_bytes"], len(b"export-bytes"))
        self.assertIn("kernel", by_mod["Built"]["checkers_s"])
        self.assertEqual(by_mod["Optional"]["status"], "skip")

        md = summary_md.read_text(encoding="utf-8")
        self.assertIn("## External Kernel Check Timing", md)
        self.assertIn("### Arena Soundness Suite", md)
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
        self.assertIn("soft warning threshold", summary_md.read_text(encoding="utf-8"))

    def test_empty_summary_path_is_noop(self):
        rc, _, _ = self._run_check("--soundness-only", "--summary-md", "", "--timing-json", "")
        self.assertEqual(rc, 0)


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

    def _run_agg(self, *args, runner):
        stdout = io.StringIO()
        stderr = io.StringIO()
        with patch.object(external, "run", runner), \
             patch.object(sys, "argv", ["external_check.py", "--exporter", str(self.binary), "--aggregate", *args]), \
             redirect_stdout(stdout), redirect_stderr(stderr):
            rc = external.main()
        return rc, stdout.getvalue(), stderr.getvalue()

    def test_aggregate_single_export_covers_all_built_modules(self):
        calls = []

        def runner(cmd, **kwargs):
            calls.append((cmd, kwargs.get("env")))
            if "stdout" in kwargs:
                kwargs["stdout"].write(b"agg-export-payload")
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
        self.assertEqual(data["aggregate"]["export_bytes"], len(b"agg-export-payload"))
        self.assertEqual(
            data["summary"],
            {"passed": 2, "skipped": 1, "failed": 0, "failure_messages": 0},
        )
        self.assertIn("### Aggregated Closure Check", summary_md.read_text(encoding="utf-8"))

    def test_aggregate_falls_back_to_per_module_to_isolate_rejection(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(b"export")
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
                kwargs["stdout"].write(b"per-mod-export")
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
                kwargs["stdout"].write(b"export")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, stdout, stderr = self._run_agg(runner=runner)
        self.assertEqual(rc, 1)
        self.assertIn("PASS BuiltA", stdout)
        self.assertIn("BuiltB: leanchecker rejected", stderr)

    def test_aggregate_keep_exports_publishes_only_on_success(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(b"agg-bytes")
            return subprocess.CompletedProcess(cmd, 0, b"", b"")

        rc, _, _ = self._run_agg("--keep-exports", runner=runner)
        self.assertEqual(rc, 0)
        kept = self.root / f"{external.AGGREGATE_MODULE}.export"
        self.assertTrue(kept.is_file())
        self.assertEqual(kept.read_bytes(), b"agg-bytes")

    def test_failed_module_count_deduplicates_multiple_diagnostics(self):
        def runner(cmd, **kwargs):
            if "stdout" in kwargs:
                kwargs["stdout"].write(b"export")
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
                kwargs["stdout"].write(b"export")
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
                kwargs["stdout"].write(b"export")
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
        # Fallback should halt immediately without re-exporting BuiltA or BuiltB
        export_targets = [target for c0, target, _ in seen_timeouts if target in ("BuiltA", "BuiltB") and c0 != "kernel"]
        # Only leanchecker ran on BuiltA/BuiltB; no per-module export started after budget exhaustion
        export_cmds = [cmd_end for c0, cmd_end, _ in seen_timeouts if cmd_end in ("BuiltA", "BuiltB")]
        self.assertEqual(len(export_cmds), 2)  # exactly the two leanchecker calls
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
                kwargs["stdout"].write(b"agg-export")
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
