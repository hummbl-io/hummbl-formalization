#!/usr/bin/env python3
"""Track External kernel check (leanchecker) CI durations over time.

Queries GitHub Actions workflow run history via `gh api` (or reads a local
JSON fixture via `--input-json`), computes p50/p95/mean/max durations and
headroom against the step/job timeout budgets, flags runs crossing `--warn-min`,
and optionally maintains a deduplicated JSONL history file (`--write-jsonl`)
so duration trends persist beyond GitHub Actions' 90-day log retention.

Stdlib only. Read-only against GitHub.

Usage:
  python3 scripts/seed_lab/ci_timing_report.py
  python3 scripts/seed_lab/ci_timing_report.py --limit 30 --format markdown
  python3 scripts/seed_lab/ci_timing_report.py --write-jsonl .cache/external/ci-timings.jsonl
"""
from __future__ import annotations

import argparse
import json
import math
import os
import subprocess
import sys
import urllib.parse
from datetime import datetime, timezone
from pathlib import Path

SCHEMA = "seed-lab.ci-timing-report.v0.1"
DEFAULT_REPO = "hummbl-io/hummbl-formalization"
DEFAULT_WORKFLOW = "Lean Action CI"
DEFAULT_JOB = "External kernel check (leanchecker)"
DEFAULT_STEP = "External check (leanchecker verdicts)"


def parse_iso_duration_seconds(started_at: str | None, completed_at: str | None) -> float | None:
    """Return non-negative elapsed seconds between two ISO-8601 UTC timestamps."""
    if not started_at or not completed_at:
        return None
    t0 = datetime.fromisoformat(started_at.replace("Z", "+00:00"))
    t1 = datetime.fromisoformat(completed_at.replace("Z", "+00:00"))
    return max(0.0, (t1 - t0).total_seconds())


def percentile(values: list[float], p: float) -> float | None:
    """Linear-interpolated percentile (0 <= p <= 100) over a list of floats."""
    if not values:
        return None
    ordered = sorted(values)
    if len(ordered) == 1:
        return ordered[0]
    rank = (p / 100.0) * (len(ordered) - 1)
    lo = math.floor(rank)
    hi = math.ceil(rank)
    if lo == hi:
        return ordered[lo]
    frac = rank - lo
    return ordered[lo] + frac * (ordered[hi] - ordered[lo])


def extract_run_record(
    run: dict,
    jobs: list[dict],
    job_name: str = DEFAULT_JOB,
    step_name: str = DEFAULT_STEP,
) -> dict | None:
    """Build a normalized timing record for one workflow run's target job."""
    target = None
    for job in jobs:
        if job.get("name") == job_name:
            target = job
            break
    if target is None:
        return None
    job_s = parse_iso_duration_seconds(target.get("started_at"), target.get("completed_at"))
    step_s = None
    for step in target.get("steps") or []:
        if step.get("name") == step_name:
            step_s = parse_iso_duration_seconds(step.get("started_at"), step.get("completed_at"))
            break
    return {
        "run_id": int(run["id"]),
        "job_id": int(target["id"]) if target.get("id") is not None else None,
        "workflow": run.get("name"),
        "event": run.get("event"),
        "branch": run.get("head_branch"),
        "head_sha": run.get("head_sha"),
        "run_conclusion": run.get("conclusion"),
        "job_conclusion": target.get("conclusion"),
        "created_at": run.get("created_at"),
        "job_started_at": target.get("started_at"),
        "job_completed_at": target.get("completed_at"),
        "job_seconds": round(job_s, 1) if job_s is not None else None,
        "job_minutes": round(job_s / 60.0, 2) if job_s is not None else None,
        "step_seconds": round(step_s, 1) if step_s is not None else None,
        "step_minutes": round(step_s / 60.0, 2) if step_s is not None else None,
        "html_url": target.get("html_url") or run.get("html_url"),
    }


def _gh_api_json(endpoint: str) -> dict:
    proc = subprocess.run(
        ["gh", "api", endpoint],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh api {endpoint} failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    return json.loads(proc.stdout)


def fetch_runs_via_gh(
    repo: str,
    workflow: str = DEFAULT_WORKFLOW,
    job_name: str = DEFAULT_JOB,
    step_name: str = DEFAULT_STEP,
    limit: int = 30,
    branch: str | None = None,
    event: str | None = None,
    max_pages: int = 5,
) -> list[dict]:
    """Fetch up to `limit` completed runs of `workflow` and extract target job timings."""
    matched_runs: list[dict] = []
    for page in range(1, max_pages + 1):
        params = ["per_page=100", f"page={page}", "status=completed"]
        if branch:
            params.append("branch=" + urllib.parse.quote(branch, safe=""))
        if event:
            params.append("event=" + urllib.parse.quote(event, safe=""))
        endpoint = f"repos/{repo}/actions/runs?" + "&".join(params)
        payload = _gh_api_json(endpoint)
        runs = payload.get("workflow_runs") or []
        if not runs:
            break
        for run in runs:
            if run.get("name") != workflow:
                continue
            matched_runs.append(run)
            if len(matched_runs) >= limit:
                break
        if len(matched_runs) >= limit or len(runs) < 100:
            break

    records: list[dict] = []
    for run in matched_runs:
        jobs_payload = _gh_api_json(f"repos/{repo}/actions/runs/{run['id']}/jobs?per_page=100")
        rec = extract_run_record(
            run,
            jobs_payload.get("jobs") or [],
            job_name=job_name,
            step_name=step_name,
        )
        if rec is not None:
            records.append(rec)
    return records


def _stats_block(values: list[float]) -> dict:
    if not values:
        return {"count": 0, "min": None, "p50": None, "mean": None, "p95": None, "max": None}
    return {
        "count": len(values),
        "min": round(min(values), 2),
        "p50": round(percentile(values, 50.0) or 0.0, 2),
        "mean": round(sum(values) / len(values), 2),
        "p95": round(percentile(values, 95.0) or 0.0, 2),
        "max": round(max(values), 2),
    }


def summarize_records(
    records: list[dict],
    warn_min: float = 60.0,
    step_budget_min: float = 75.0,
    job_budget_min: float = 90.0,
    repo: str = DEFAULT_REPO,
    workflow: str = DEFAULT_WORKFLOW,
    job_name: str = DEFAULT_JOB,
    step_name: str = DEFAULT_STEP,
) -> dict:
    """Compute duration percentiles, timeout headroom, and threshold alerts."""
    successful = [
        r for r in records
        if r.get("job_conclusion") == "success" and r.get("job_minutes") is not None
    ]
    non_success = [r for r in records if r not in successful]

    job_mins = [float(r["job_minutes"]) for r in successful if r.get("job_minutes") is not None]
    step_mins = [float(r["step_minutes"]) for r in successful if r.get("step_minutes") is not None]

    job_stats = _stats_block(job_mins)
    step_stats = _stats_block(step_mins)

    warnings: list[dict] = []
    for rec in successful:
        jmin = float(rec["job_minutes"])
        smin = float(rec["step_minutes"]) if rec.get("step_minutes") is not None else None
        if jmin >= warn_min or (smin is not None and smin >= warn_min):
            warnings.append({
                "run_id": rec["run_id"],
                "branch": rec.get("branch"),
                "created_at": rec.get("created_at"),
                "job_minutes": jmin,
                "step_minutes": smin,
            })

    job_headroom = (
        round(job_budget_min - float(job_stats["max"]), 2)
        if job_stats["max"] is not None
        else None
    )
    step_headroom = (
        round(step_budget_min - float(step_stats["max"]), 2)
        if step_stats["max"] is not None
        else None
    )

    return {
        "schema": SCHEMA,
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo": repo,
        "workflow": workflow,
        "job": job_name,
        "step": step_name,
        "budgets": {
            "warn_min": warn_min,
            "step_budget_min": step_budget_min,
            "job_budget_min": job_budget_min,
        },
        "counts": {
            "total_records": len(records),
            "successful": len(successful),
            "non_success": len(non_success),
        },
        "job_minutes": job_stats,
        "step_minutes": step_stats,
        "headroom_minutes": {
            "job_vs_max": job_headroom,
            "step_vs_max": step_headroom,
        },
        "warnings": warnings,
        "records": records,
    }


def merge_jsonl_history(path: Path, new_records: list[dict]) -> int:
    """Merge records into a JSONL log deduplicated by run_id (newest last)."""
    by_id: dict[int, dict] = {}
    if path.is_file():
        for line in path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            item = json.loads(line)
            if "run_id" in item:
                by_id[int(item["run_id"])] = item
    for rec in new_records:
        if "run_id" in rec:
            by_id[int(rec["run_id"])] = rec

    ordered = sorted(
        by_id.values(),
        key=lambda r: (str(r.get("created_at") or ""), int(r["run_id"])),
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    content = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in ordered)
    tmp.write_text(content, encoding="utf-8", newline="\n")
    tmp.replace(path)
    return len(ordered)


def _fmt_min(val: float | None) -> str:
    return "-" if val is None else f"{val:.1f}m"


def render_text(summary: dict) -> str:
    """Render a compact terminal summary and recent-runs table."""
    js = summary["job_minutes"]
    ss = summary["step_minutes"]
    hr = summary["headroom_minutes"]
    b = summary["budgets"]
    c = summary["counts"]
    lines = [
        f"CI Timing Report: {summary['repo']} / {summary['workflow']} / {summary['job']}",
        f"Runs: {c['successful']} successful, {c['non_success']} non-success ({c['total_records']} total)",
        (
            f"Job duration  (min): min={_fmt_min(js['min'])} p50={_fmt_min(js['p50'])} "
            f"mean={_fmt_min(js['mean'])} p95={_fmt_min(js['p95'])} max={_fmt_min(js['max'])} "
            f"| headroom vs {b['job_budget_min']:.0f}m: {_fmt_min(hr['job_vs_max'])}"
        ),
        (
            f"Step duration (min): min={_fmt_min(ss['min'])} p50={_fmt_min(ss['p50'])} "
            f"mean={_fmt_min(ss['mean'])} p95={_fmt_min(ss['p95'])} max={_fmt_min(ss['max'])} "
            f"| headroom vs {b['step_budget_min']:.0f}m: {_fmt_min(hr['step_vs_max'])}"
        ),
    ]
    if summary["warnings"]:
        lines.append(
            f"WARNINGS (>= {b['warn_min']:.1f}m): {len(summary['warnings'])} run(s) crossed threshold"
        )
        for w in summary["warnings"]:
            lines.append(
                f"  WARN run={w['run_id']} branch={w.get('branch')} "
                f"job={_fmt_min(w.get('job_minutes'))} step={_fmt_min(w.get('step_minutes'))}"
            )
    lines.append("")
    lines.append(
        f"{'RunID':<12} {'Concl':<10} {'Job':>7} {'Step':>7} {'Event':<13} {'Branch':<34} {'CreatedAt'}"
    )
    for rec in summary["records"]:
        br = str(rec.get("branch") or "")[:33]
        lines.append(
            f"{rec['run_id']:<12} {str(rec.get('job_conclusion') or '-'):<10} "
            f"{_fmt_min(rec.get('job_minutes')):>7} {_fmt_min(rec.get('step_minutes')):>7} "
            f"{str(rec.get('event') or '-'):<13} {br:<34} {rec.get('created_at') or '-'}"
        )
    return "\n".join(lines) + "\n"


def _escape_md_cell(value: object) -> str:
    """Escape GFM table delimiters and line breaks while preserving '-' fallback."""
    if value is None or value == "":
        return "-"
    return str(value).replace("|", "\\|").replace("\r", " ").replace("\n", " ")


def render_markdown(summary: dict) -> str:
    """Render a Markdown table suitable for PR comments, docs, or step summaries."""
    js = summary["job_minutes"]
    ss = summary["step_minutes"]
    hr = summary["headroom_minutes"]
    b = summary["budgets"]
    c = summary["counts"]
    lines = [
        f"## Leanchecker CI Duration Trend (`{summary['repo']}`)",
        "",
        f"- **Job:** `{summary['job']}` ({c['successful']} successful, {c['non_success']} non-success)",
        (
            f"- **Job duration:** min `{_fmt_min(js['min'])}` · p50 `{_fmt_min(js['p50'])}` · "
            f"p95 `{_fmt_min(js['p95'])}` · max `{_fmt_min(js['max'])}` "
            f"(headroom vs `{b['job_budget_min']:.0f}m`: `{_fmt_min(hr['job_vs_max'])}`)"
        ),
        (
            f"- **Step duration:** min `{_fmt_min(ss['min'])}` · p50 `{_fmt_min(ss['p50'])}` · "
            f"p95 `{_fmt_min(ss['p95'])}` · max `{_fmt_min(ss['max'])}` "
            f"(headroom vs `{b['step_budget_min']:.0f}m`: `{_fmt_min(hr['step_vs_max'])}`)"
        ),
        "",
    ]
    if summary["warnings"]:
        lines.append(
            f"> **Threshold alert:** {len(summary['warnings'])} successful run(s) met or exceeded "
            f"`{b['warn_min']:.1f}m`."
        )
        lines.append("")
    lines.append("| Run | Conclusion | Job | Step | Event | Branch | Created |")
    lines.append("|---|---|---:|---:|---|---|---|")
    for rec in summary["records"]:
        conclusion = _escape_md_cell(rec.get("job_conclusion"))
        event = _escape_md_cell(rec.get("event"))
        branch = _escape_md_cell(rec.get("branch"))
        created_at = _escape_md_cell(rec.get("created_at"))
        lines.append(
            f"| `{rec['run_id']}` | {conclusion} | "
            f"{_fmt_min(rec.get('job_minutes'))} | {_fmt_min(rec.get('step_minutes'))} | "
            f"{event} | `{branch}` | {created_at} |"
        )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Track External kernel check (leanchecker) CI run durations."
    )
    ap.add_argument("--repo", default=DEFAULT_REPO, help="GitHub owner/repo")
    ap.add_argument("--workflow", default=DEFAULT_WORKFLOW, help="Workflow display name")
    ap.add_argument("--job", default=DEFAULT_JOB, help="Target job name")
    ap.add_argument("--step", default=DEFAULT_STEP, help="Target step name inside the job")
    ap.add_argument("--limit", type=int, default=30, help="Maximum completed runs to inspect")
    ap.add_argument("--branch", default=None, help="Optional branch filter")
    ap.add_argument("--event", default=None, help="Optional GitHub event filter (push, pull_request)")
    ap.add_argument("--warn-min", type=float, default=60.0, help="Soft warning threshold in minutes")
    ap.add_argument("--step-budget-min", type=float, default=75.0, help="Step timeout budget in minutes")
    ap.add_argument("--job-budget-min", type=float, default=90.0, help="Job timeout budget in minutes")
    ap.add_argument(
        "--fail-on-warn",
        action="store_true",
        help="exit with code 2 when any successful run meets or exceeds --warn-min",
    )
    ap.add_argument(
        "--input-json",
        default=None,
        help="read pre-fetched normalized timing records from a JSON file (list or {records: [...]})",
    )
    ap.add_argument(
        "--write-jsonl",
        default=None,
        help="merge fetched records into a deduplicated JSONL history log at PATH",
    )
    ap.add_argument(
        "--format",
        choices=("text", "markdown", "json"),
        default="text",
        help="output format (default: text)",
    )
    args = ap.parse_args(argv)
    if args.limit < 1:
        ap.error("--limit must be at least 1")
    for flag, val in (
        ("--warn-min", args.warn_min),
        ("--step-budget-min", args.step_budget_min),
        ("--job-budget-min", args.job_budget_min),
    ):
        if val <= 0:
            ap.error(f"{flag} must be positive")

    if args.input_json:
        raw = json.loads(Path(args.input_json).read_text(encoding="utf-8"))
        records = raw["records"] if isinstance(raw, dict) and "records" in raw else raw
        if not isinstance(records, list):
            print("CI TIMING FAIL: --input-json must contain a list or {records: [...]}", file=sys.stderr)
            return 1
        if args.branch:
            records = [r for r in records if r.get("branch") == args.branch]
        if args.event:
            records = [r for r in records if r.get("event") == args.event]
        records = records[: args.limit]
    else:
        try:
            records = fetch_runs_via_gh(
                repo=args.repo,
                workflow=args.workflow,
                job_name=args.job,
                step_name=args.step,
                limit=args.limit,
                branch=args.branch,
                event=args.event,
            )
        except RuntimeError as exc:
            print(f"CI TIMING FAIL: {exc}", file=sys.stderr)
            return 1

    if args.write_jsonl and args.write_jsonl.strip():
        merge_jsonl_history(Path(args.write_jsonl), records)

    summary = summarize_records(
        records,
        warn_min=args.warn_min,
        step_budget_min=args.step_budget_min,
        job_budget_min=args.job_budget_min,
        repo=args.repo,
        workflow=args.workflow,
        job_name=args.job,
        step_name=args.step,
    )

    if args.format == "json":
        print(json.dumps(summary, indent=2, ensure_ascii=False))
    elif args.format == "markdown":
        print(render_markdown(summary), end="")
    else:
        print(render_text(summary), end="")

    if args.fail_on_warn and summary["warnings"]:
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
