#!/usr/bin/env python3
"""Ask Rego, Cedar, Dafny and TLA+ the questions the Lean kill switch model answers.

Usage: python tests/policy_languages/run.py [language...]

The right answers are `mode_action_matrix` in
tests/conformance/fixtures/kill_switch_cost_governor_traces.json, which Lean wrote.
Each language must give all 12. A copy of each program with one deliberate fault must
also be caught, so a check that cannot fail does not count as a pass.

Tools come from PATH, or from OPA, CEDAR, DAFNY (Dafny.dll or dafny) and TLA_JAR.
Nothing is downloaded. Exits 1 unless every chosen language passes; a missing tool is
"not run", never a pass. Agreement is on these 12 cases. It says nothing about a
running kill switch. Dafny also proves that a stop is only lifted with both approvals, and
TLA+ checks the same rule in every reachable state. Stdlib only.

Last full run, 2026-12-23: OPA 1.23.3, Cedar 4.16.0, Dafny 4.11.0 on .NET 10, TLC 1.7.4.
All four passed and all six faults were caught. CI does not install these tools. It runs
only tests/test_policy_languages.py, which tests this script.
"""
from __future__ import annotations

import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parent / "conformance" / "fixtures" / "kill_switch_cost_governor_traces.json"
TIMEOUT = 180
Table = dict[tuple[str, str], bool]
ROW = re.compile(r"^(?:ROW |Mode\.)?(\w+) (?:Tier\.)?(\w+) (true|false)$", re.IGNORECASE)


class NotRun(Exception):
    """The tool is missing."""


def expected() -> Table:
    matrix = json.loads(FIXTURE.read_text(encoding="utf-8"))["kill_switch"]["mode_action_matrix"]
    return {(mode, tier): allowed for mode, tiers in matrix.items() for tier, allowed in tiers.items()}


def tool(variable: str, name: str) -> str:
    found = os.environ.get(variable) or shutil.which(name)
    if not found or not (Path(found).is_file() or shutil.which(found)):
        raise NotRun(f"{name} not found; put it on PATH or set {variable}")
    return found


def call(*argv: str) -> subprocess.CompletedProcess:
    return subprocess.run(argv, capture_output=True, text=True, encoding="utf-8", errors="replace",
                          timeout=TIMEOUT, check=False)


def finished(done: subprocess.CompletedProcess, *codes: int) -> subprocess.CompletedProcess:
    """The run, if it ended normally. Answers printed before a crash do not count."""
    if done.returncode not in codes:
        raise ValueError(f"the program stopped with exit code {done.returncode}: {(done.stderr or done.stdout).strip()[-200:]}")
    return done


def rows(output: str) -> Table:
    """Table rows in a program's output. A repeated row is an error."""
    found: Table = {}
    for line in output.splitlines():
        if m := ROW.match(line.strip().strip('"')):
            if (m[1], m[2]) in found:
                raise ValueError(f"two answers for {m[1]} {m[2]}")
            found[m[1], m[2]] = m[3].lower() == "true"
    return found


def rego(program: Path, work: Path) -> tuple[Table, str]:
    opa, found = tool("OPA", "opa"), {}
    for mode, tier in expected():
        question = work / f"{mode}-{tier}.json"
        question.write_text(json.dumps({"mode": mode, "tier": tier}), encoding="utf-8")
        done = call(opa, "eval", "-f", "raw", "-d", str(program), "-i", str(question), "data.kill_switch.allow")
        if done.returncode == 0 and done.stdout.strip() in ("true", "false"):
            found[mode, tier] = done.stdout.strip() == "true"
    return found, ""


def cedar(program: Path, work: Path) -> tuple[Table, str]:
    binary, found = tool("CEDAR", "cedar"), {}
    (work / "entities.json").write_text("[]", encoding="utf-8")
    for mode, tier in expected():
        context = work / f"{mode}-{tier}.json"
        context.write_text(json.dumps({"mode": mode}), encoding="utf-8")
        done = call(binary, "authorize", "--schema", str(HERE / "kill_switch.cedarschema"), "--policies", str(program),
                    "--entities", str(work / "entities.json"), "--principal", 'Agent::"a"',
                    "--action", f'Action::"{tier}"', "--resource", 'System::"s"', "--context", str(context))
        answers = [x for x in done.stdout.split() if x in ("ALLOW", "DENY")]
        if len(answers) == 1:
            finished(done, 0 if answers[0] == "ALLOW" else 2)  # cedar exits 2 for DENY
            found[mode, tier] = answers[0] == "ALLOW"
    return found, ""


def dafny(program: Path, work: Path) -> tuple[Table, str]:
    binary = tool("DAFNY", "dafny")
    start = [tool("DOTNET", "dotnet"), binary] if binary.endswith(".dll") else [binary]
    # Dafny exits 4 when a proof fails.
    proof = finished(call(*start, "verify", str(program)), 0, 4)
    done = finished(call(*start, "run", "--no-verify", str(program)), 0)
    count = re.search(r"finished with (\d+) verified, (\d+) error", proof.stdout)
    verified, errors = map(int, count.groups()) if count else (0, 0)
    if (proof.returncode == 0) != (errors == 0) or not verified + errors:
        raise ValueError(f"the prover gave no clear result: {proof.stdout.strip()[-200:]}")
    return rows(done.stdout), "a proof failed" if errors else ""


def tla(program: Path, work: Path) -> tuple[Table, str]:
    jar, java = tool("TLA_JAR", "tla2tools.jar"), tool("JAVA", "java")
    module = work / "KillSwitch.tla"  # TLC needs the file to be named after its module
    module.write_text(program.read_text(encoding="utf-8"), encoding="utf-8")
    module.with_suffix(".cfg").write_text(
        "SPECIFICATION Spec\nPROPERTY NoUnauthorizedDowngrade\nCHECK_DEADLOCK FALSE\n", encoding="utf-8")
    # TLC exits 12 or 13 when a rule does not hold.
    done = finished(call(java, "-Xmx500m", "-cp", jar, "tlc2.TLC", "-metadir", str(work / "states"), str(module)), 0, 12, 13)
    if done.returncode == 0 and "No error has been found" not in done.stdout:
        raise ValueError(f"TLC gave no clear result: {done.stdout.strip()[-200:]}")
    return rows(done.stdout), "the two-key rule does not hold" if done.returncode else ""


FAULT_CELL = ("haltAll", "readOnly")  # the one answer every "table" fault changes
# language: (program, function, faults). Each fault is (what it breaks, old text, new text).
LANGUAGES = {
    "rego": ("kill_switch.rego", rego, [("table", '"readOnly": 2', '"readOnly": 3')]),
    "cedar": ("kill_switch.cedar", cedar, [("table", 'context.mode == "haltAll"', 'context.mode == "haltall"')]),
    "dafny": ("kill_switch.dfy", dafny, [("table", "case readOnly => 2", "case readOnly => 3"),
                                         ("two keys", "if a && d then", "if a || d then")]),
    "tla": ("KillSwitch.tla", tla, [("table", 't = "readOnly" -> 2', 't = "readOnly" -> 3'),
                                    ("two keys", "IF a /\\ d THEN", "IF a \\/ d THEN")]),
}


def check(language: str) -> tuple[str, str]:
    name, ask, faults = LANGUAGES[language]
    want, source = expected(), (HERE / name).read_text(encoding="utf-8")
    try:
        with tempfile.TemporaryDirectory() as folder:
            good = Path(folder, "good")
            good.mkdir()
            got, trouble = ask(HERE / name, good)
            wrong = [f"{m} {t}" for (m, t) in want if got.get((m, t)) != want[m, t]]
            if wrong or trouble or got.keys() != want.keys():
                return "FAIL", trouble or f"differs from Lean on {', '.join(wrong) or 'extra rows'}"
            for number, (label, old, new) in enumerate(faults):
                if source.count(old) != 1:
                    return "FAIL", f"cannot make the {label} fault"
                bad = Path(folder, f"bad{number}")
                (bad / "work").mkdir(parents=True)
                (bad / name).write_text(source.replace(old, new), encoding="utf-8")
                got, trouble = ask(bad / name, bad / "work")
                # The fault itself must show, and nothing else may change.
                changed = {cell for cell in want.keys() | got.keys() if got.get(cell) != want.get(cell)}
                if changed != ({FAULT_CELL} if label == "table" else set()) or (label != "table" and not trouble):
                    return "FAIL", f"the {label} fault was not caught"
    except NotRun as error:
        return "not run", str(error)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        return "FAIL", str(error)[:300]
    return "pass", f"{len(want)}/{len(want)} answers, {len(faults)}/{len(faults)} faults caught"


def main(argv: list[str]) -> int:
    chosen = argv or list(LANGUAGES)
    if unknown := [x for x in chosen if x not in LANGUAGES]:
        print(f"unknown language: {', '.join(unknown)}")
        return 2
    with concurrent.futures.ThreadPoolExecutor(len(LANGUAGES)) as pool:
        results = list(zip(chosen, pool.map(check, chosen)))
    for language, (status, detail) in results:
        print(f"{language:<6} {status:<8} {detail}")
    return 0 if all(status == "pass" for _, (status, _) in results) else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
