"""Read-only downstream checks. Run with --help for offline inputs."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

if __package__:
    from .seed_lab import admit
    from .seed_lab import statement_identity as identity
else:
    from seed_lab import admit
    from seed_lab import statement_identity as identity

ROOT = Path(__file__).resolve().parents[1]
REPO = "hummbl-io/hummbl-formalization"
ROOM_SCOPE = {
    "HummblFormalization/FieldCarrier.lean": "d458bf6eb3edc7155823c5dcd735594dc6130cdb899c0db99871098c37cf5254",
    "HummblFormalization/CriticalLineExhibit.lean": "ec6d026464a7565b1a489100c32b529beaf59035a3bf33045cdd8c1cca1d17a6",
    "HummblFormalization/SeedLab.lean": "07af2eb6ade65d4130f750a4294e1121f1e9cb7f75338e8b9ec89dfb528d3f07",
}
ROOMS = set(ROOM_SCOPE)
CODEC = "research/seed-lab/comparison/v1/Codec.lean"
CYCLE = "HummblFormalization/TransformationAlgebra.lean"
ORDER = ("P", "IN", "CO", "DE", "RE", "SY")
TRACES = "kill_switch_cost_governor_traces.json"
FIXTURES = {
    "oss": (TRACES, "packages/python/hummbl-governance/tests/fixtures/lean_conformance/" + TRACES),
    "production": (TRACES, "platform/test/fixtures/lean_conformance/" + TRACES),
    "crosswalk": ("base120_numeral_vectors.json", "conformance/base120.lean-vectors.v0.1.json"),
}
REGISTRY = "Base120_Canonical_Model_Registry.yaml"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def lf(data):
    return data.replace(b"\r\n", b"\n")


def modules():
    return {p.relative_to(ROOT).as_posix()
            for p in (ROOT / "HummblFormalization").rglob("*.lean")} | {CODEC}


def check_definitions(src, namespace, expected):
    """Match entire declarations in the simple namespace layout used by the two lexicons."""
    code = identity.code_mask(src)
    scope, seen = [], set()
    # A continuation starting on the left must never truncate a checked body.
    boundary = re.compile(r"(?m)^(?=namespace\b|end\b|def\b|theorem\b|lemma\b)")
    require(not re.search(r"(?m)^[ \t]+(?:namespace|end|section)\b|^(?:noncomputable +)?section\b", code),
            "SF-008 unsupported scope layout")
    for chunk in boundary.split(code):
        words = chunk.split()
        if not words:
            continue
        if words[0] == "namespace":
            scope.append(words[1])
        elif words[0] == "end":
            require(scope and len(words) > 1 and words[1] == scope.pop(), "SF-008 scope mismatch")
        elif words[0] == "def" and len(words) > 1 and words[1] in expected:
            name = words[1]
            require(name not in seen and ".".join(scope) == namespace and
                    words == expected[name].split(), f"SF-008 {name} scope or full definition changed")
            seen.add(name)
    require(not scope and seen == expected.keys(), "SF-008 missing or ambiguous definition")


def check_cycle(src):
    ops = ", ".join("HexadOp." + op for op in ORDER)
    check_definitions(src, "HummblFormalization.TransformationAlgebra",
                      {"hexadCycle": f"def hexadCycle : Program := [{ops}]"})


def ledger():
    """Return one row per admitted statement, preserving the original review axes."""
    check_cycle((ROOT / CYCLE).read_text(encoding="utf-8"))
    claims = read(ROOT / "research/claims-index.json")["claims"]
    sources = modules()
    namespaces = {spec["module"]: spec["namespace"] for spec in admit.CORE_MANIFESTS
                  if "namespace" in spec}
    rows, used, seen = {}, set(), set()
    for path in sorted((ROOT / "research").glob("*/admitted.json")):
        data = read(path)
        mod = data["module"]
        require(mod in sources and mod not in seen, f"Missing or duplicate module {mod}")
        seen.add(mod)
        require(data["statement_identity"] == identity.VERSION, f"Identity version at {mod}")
        source = (ROOT / mod).read_text(encoding="utf-8")
        namespace = namespaces.get(mod)
        if namespace is not None or data.get("namespace") is not None:
            require(data.get("namespace") == (namespace or admit.ns_of(mod)),
                    f"Namespace drift at {mod}")
        declarations = identity.declarations(source, mod, namespace=namespace)
        imports = re.findall(r"(?m)^import\s+(\S+)", identity.code_mask(source))
        for s in data["statements"]:
            sid, cid = s["id"], s["bibliography_claim_id"]
            require(sid not in rows and cid in claims and cid not in used,
                    f"Duplicate statement or missing/duplicate claim at {sid}")
            used.add(cid)
            require(s["formal_result"] in ("proved", "refuted", "unresolved"),
                    f"Unexpected result at {sid}")
            require(declarations.get(s["name"]) == s["text"] and
                    identity.digest(mod, s["name"], s["text"]) == s["sha256"],
                    f"Declaration or identity drift at {sid}")
            rows[sid] = {
                **s, "module": mod, "manifest": path.relative_to(ROOT).as_posix(),
                "statement_identity": data["statement_identity"],
                "admission_toolchain": data["toolchain"], "admission_imports": data["imports"],
                "source_imports": imports,
                "semantic_review": data["semantic_review"],
                "semantic_review_ref": data.get("semantic_review_ref"),
                "waiver": data.get("waiver"), "claim": claims[cid],
                # An explicit reviewed link is required to associate a computational result.
                "computational_evidence": None,
            }
    require(rows and used == set(claims), "Empty ledger or unlinked bibliography claims")
    return rows


def fingerprint(paths):
    h = hashlib.sha256()
    for name in sorted(paths):
        h.update(name.encode() + b"\0")
        h.update(hashlib.sha256(lf((ROOT / name).read_bytes())).digest())
    return h.hexdigest()


def inputs():
    manifests = {p.relative_to(ROOT).as_posix() for p in (ROOT / "research").glob("*/admitted.json")}
    fixtures = ROOT / "tests/conformance/fixtures"
    room_manifests = {name for name in manifests if read(ROOT / name)["module"] in ROOMS}
    groups = {
        "gyre-library-and-admissions": modules() | manifests | {"HummblFormalization.lean", "Main.lean"} |
            {"LICENSE-MIT", "research/claims-index.json", "scripts/seed_lab/statement_identity.py"},
        "gyre-room-sources": ROOMS | room_manifests,
        "wolfram-hexad": {CYCLE, "HummblFormalization/Base120/BondingRules.lean"},
        "toolchain": {"lean-toolchain", "lakefile.toml", "lake-manifest.json"},
        "all-fixtures": {p.relative_to(ROOT).as_posix() for p in fixtures.parent.rglob("*") if p.suffix in (".json", ".lean")},
        **{name: {"tests/conformance/fixtures/" + src} for name, (src, _) in FIXTURES.items()},
    }
    return {label: fingerprint(paths) for label, paths in groups.items()}


def changed(before, after):
    return sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k))


def git(repo, *args, stdin=None):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args],
        env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"},
        input=stdin, timeout=40,
    )


def revision(value):
    require(re.fullmatch("[0-9a-f]{40}", value), "Provide a full lower-case Git SHA")
    return value


def tree(repo, sha, *paths):
    out = git(repo, "ls-tree", "-r", revision(sha), "--", *paths)
    return {line.split("\t", 1)[1]: line.split()[2] for line in out.decode().splitlines()}


def blob(repo, sha, path):
    return git(repo, "cat-file", "blob", revision(sha) + ":" + path)


def index(items, key):
    result = {item[key]: item for item in items}
    require(len(items) == len(result), f"Duplicate {key}")
    return result


def check_entries(row, entry, room=False):
    expected = {"id": row["id"], "name": row["name"], "kind": row["kind"]}
    if room:
        expected.update(text=row["text"], sha256=row["sha256"],
                        formal_result=row["formal_result"], claim_id=row["bibliography_claim_id"],
                        claim_text=row["claim"]["text"])
    else:
        expected.update(signature=row["text"], result=row["formal_result"], claim=row["claim"]["text"])
    for key, value in expected.items():
        require(entry[key] == value, f"Gyre {row['id']} differs in {key}")


def check_room(path, item, commit):
    # Pin the reviewed exhibit framing independently of upstream mathematics.
    framing = [item[k] for k in ("room", "room_name", "scope_note", "not_list")]
    require(hashlib.sha256(json.dumps(framing, sort_keys=True).encode()).hexdigest() == ROOM_SCOPE[path],
            f"Review Gyre attribution or scope at {path}")
    require(item["module"] == path.removesuffix(".lean").replace("/", ".") and
            item["source_url"] == f"https://github.com/{REPO}/blob/{commit}/{path}",
            f"Gyre module or URL at {path}")


def library_entries(item):
    text, path = item["text"].replace("\r\n", "\n"), item["path"]
    code = identity.code_mask(text)
    names = {}
    starts = {i: m.start() for i, m in enumerate(re.finditer(r"(?m)^", code), 1)
              if re.match(r"(theorem|def)\b", code[m.start():m.start() + 8])}
    for number, line in enumerate(code.split("\n"), 1):
        match = re.match(r"^(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                         r"(?:theorem|lemma)\s+([^\s:(\[{]+)", line.strip())
        if match:
            names[number] = match[1]
    for number, entry in index(item["entries"], "line").items():
        if "id" not in entry:
            require(entry.keys() == {"line", "name"}, f"Unregistered Gyre claim at {path}:{number}")
        else:
            signature = entry["signature"]
            # The ledger already established the qualified signature. Bind this
            # line to its sole complete active occurrence, ignoring quotations.
            hits = []
            for line, start in starts.items():
                if not text.startswith(signature, start):
                    continue
                after = code[start + len(signature):]
                if entry["kind"] == "theorem" and not after.lstrip().startswith(":="):
                    continue
                hits.append(line)
            require(type(number) is int and hits == [number], f"Gyre declaration line at {path}:{number}")
            if entry["kind"] != "theorem":
                continue
        require(names.pop(number, None) == entry["name"], f"Gyre theorem at {path}:{number}")
    require(not names, f"Missing Gyre declarations in {path}")
    return index([e for e in item["entries"] if "id" in e], "id")


def check_viewer_assignment(src, variable, digest):
    # Both viewer files put the assignment immediately after their import/comment
    # preamble. Accept only this layout. A match in a string or comment is inert.
    named = r'import \{ \w+(?:, \w+)* \} from "[^"\\\r\n]+";'
    # Comments already consume trailing spaces. Only imports need a separate
    # whitespace match, or a stale digest makes each comment retry every split.
    preamble = rf'(?:\s*(?://[^\r\n]*|{named}[ \t]*)\r?\n)*'
    export = "export " if variable == "verificationDigest" else ""
    pattern = preamble + rf'\s*{export}const {variable}\s*=\s*"{digest}";'
    require(re.match(pattern, src), f"Gyre viewer digest for {variable}")


def check_viewer(directory, public):
    for filename, viewer, variable in (
        ("library.json", "src/components/proofs/library.tsx", "digest"),
        ("verification.json", "src/lib/proofs/load.ts", "verificationDigest"),
    ):
        digest = hashlib.sha256((public / filename).read_bytes()).hexdigest()
        check_viewer_assignment((directory / viewer).read_text(encoding="utf-8"), variable, digest)
    record = read(public / "verification.json")
    catalog = (directory / "src/data/proof-atlas.json").read_bytes()
    require(record["schema"] == "gyre.lean-replay.v1" and
            record["checks"] == ["compile", "leanchecker", "#print axioms"] and
            record["catalogSha256"] == hashlib.sha256(catalog).hexdigest(), "Gyre replay or catalog")
    codes = [f"{family}{i}" for family in ORDER for i in range(1, 21)]
    require([item["code"] for item in json.loads(catalog)] == codes, "Gyre model order")
    studies = {"Families", "OrderSpace", "Coordinates", "FamilyCounts", "ExplorerChecks",
               "SequenceStudy", "Museum", "FieldStudy", "Admission", "Routes", "Accounting"}
    require(record["modules"].keys() == set(codes) | studies, "Gyre receipt inventory")
    return record["modules"]


def pin_paths(pinned, rows):
    expected = modules() | {row["manifest"] for row in rows.values()}
    expected |= {"research/claims-index.json", "LICENSE-MIT"}
    selected = {p for p in pinned if p in ("LICENSE-MIT", "research/claims-index.json", CODEC)
                or p.startswith("HummblFormalization/") and p.endswith(".lean")
                or p.startswith("research/") and p.endswith("/admitted.json")}
    require(selected == expected, f"Gyre pin inventory mismatch: {sorted(selected ^ expected)}")
    return sorted(expected)


def check_pin(commit, pinned, rows):
    # Compare consumed files only. A documentation-only commit can reuse an older pin.
    names = pin_paths(pinned, rows)
    ids = [pinned[name] for name in names]
    raw = git(ROOT, "cat-file", "--batch", stdin=("\n".join(ids) + "\n").encode())
    pos = 0
    for name in names:
        end = raw.index(b"\n", pos)
        size = int(raw[pos:end].split()[2])
        pos = end + 1
        require(lf(raw[pos:pos + size]) == lf((ROOT / name).read_bytes()),
                f"Gyre pin {commit} differs from current {name}")
        pos += size + 1


def projections(rows, records, commit, room=False):
    key = "source_path" if room else "path"
    by_module = index(records, key)
    wanted = ROOMS if room else modules()
    require(by_module.keys() == wanted, f"Gyre module set differs: {by_module.keys() ^ wanted}")
    grouped = {path: {} for path in wanted}
    for sid, row in rows.items():
        if row["module"] in grouped:
            grouped[row["module"]][sid] = row
    count = 0
    for path, item in by_module.items():
        expected = grouped[path]
        if room:
            check_room(path, item, commit)
            entries = index(item["statements"], "id")
        else:
            require(lf(item["text"].encode()) == lf((ROOT / path).read_bytes()), f"Gyre source {path}")
            entries = library_entries(item)
        require(entries.keys() == expected.keys(), f"Gyre statement set at {path}")
        if not expected:
            require(not room and all(item[k] is None for k in ("review", "toolchain", "manifest")),
                    f"Unexpected Gyre admission at {path}")
            continue
        first = next(iter(expected.values()))
        require(item["toolchain"] == first["admission_toolchain"], f"Gyre compiler at {path}")
        if room:
            for field in ("semantic_review", "statement_identity", "semantic_review_ref", "waiver"):
                require(item.get(field) == first[field], f"Gyre {field} at {path}")
        else:
            require(item["review"] == first["semantic_review"] and item["manifest"] == first["manifest"],
                    f"Gyre review or manifest at {path}")
        for sid, row in expected.items():
            check_entries(row, entries[sid], room)
        count += len(entries)
    return count


def gyre(directory, rows, base120):
    public = directory / "public/lean"
    lib = read(public / "library.json")
    rooms = read(directory / "src/data/formalization-snapshot.json")
    commit = revision(lib["commit"])
    require(lib["schema"] == "gyre.lean-library.v1" and
            rooms["schema"] == "gyre.formalization-snapshot.v0.2" and
            lib["repo"] == rooms["source"]["repo"] == REPO and
            commit == rooms["source"]["commit"], "Gyre schemas or source pins differ")
    require(lf(lib["license"].encode()) == lf((ROOT / "LICENSE-MIT").read_bytes()), "Gyre license")
    pinned = tree(ROOT, commit, "HummblFormalization", "research", "LICENSE-MIT")
    check_pin(commit, pinned, rows)
    for item in lib["modules"]:
        require(pinned[item["path"]] == item["blob"], f"Gyre blob at {item['path']}")
    nlib = projections(rows, lib["modules"], commit)
    nrooms = projections(rows, rooms["modules"], commit, room=True)
    receipt = check_viewer(directory, public)
    files = {p.stem: p.read_bytes() for p in public.glob("*.lean")}
    require(files.keys() == receipt.keys(), "Gyre lesson inventory")
    for name, data in files.items():
        require(hashlib.sha256(data).hexdigest() == receipt[name]["sha256"], f"Gyre receipt {name}")
    upstream = tree(*base120, REGISTRY, "base120/operators")
    for family in ORDER:
        for number in range(1, 21):
            name = f"{family}{number}"
            folder = "inv" if family == "IN" else family.lower()
            operator = f"base120/operators/{folder}/{name.lower()}.py"
            sid = f"base120-{name.lower()}-defined"
            manifest = rows[sid]["manifest"]
            lines = files[name].decode().splitlines()
            for expected in (f"Base120 registry v1.0.0 at {base120[1]}",
                             f"{REGISTRY} · {upstream[REGISTRY]}", f"{operator} · {upstream[operator]}",
                             f"Formalization lineage at {commit}", f"{sid} · {pinned[manifest]}"):
                require(expected in lines, f"Gyre lineage at {name}: expected {expected}")
    return {"library_modules": len(lib["modules"]), "library_statements": nlib,
            "room_statements": nrooms, "lesson_files": len(files), "operator_links": 120,
            "formalization_pin": commit}


def registry_records(text):
    # Only accept the canonical plain three-line records. Fail on any new format.
    # Consume every non-comment line, including both ends of the document.
    # A second mapping key after governance must not override the parsed list.
    header = ["schema_version: base120.schema.v1", "canonical: true", "models:"]
    footer = ["governance:", "  freeze_status: FROZEN",
              "  change_policy: GOVERNED_VERSION_BUMP_ONLY", "  hash_algorithm: SHA-256"]
    require(not re.search(r"[\x00-\x09\x0b-\x1f\x85\u2028\u2029]", text), "Registry control character")
    # Only ASCII spaces introduce YAML indentation. A nonbreaking space can
    # make an apparent comment part of the preceding plain scalar.
    content = [line for line in text.split("\n") if line.strip(" ") and not line.lstrip(" ").startswith("#")]
    require(content[:len(header)] == header and content[-len(footer):] == footer,
            "Registry envelope changed")
    lines = content[len(header):-len(footer)]
    require(len(lines) == 360, "Registry record count or layout changed")
    pattern = r"  - id: (\w+)\n    name: (.+)\n    definition: (.+)"
    matches = []
    for start in range(0, len(lines), 3):
        match = re.fullmatch(pattern, "\n".join(lines[start:start + 3]))
        require(match is not None, "Unsupported registry record")
        for scalar in match.groups()[1:]:
            require(scalar[0].isalpha() and scalar == scalar.strip()
                    and " #" not in scalar and ": " not in scalar and not scalar.endswith(":")
                    and scalar.lower() not in {"null", "true", "false", "on", "off", "yes", "no"},
                    "Unsupported registry scalar")
        matches.append(match.groups())
    records = {code: (name, definition) for code, name, definition in matches}
    keys = [(family, i) for family in ORDER for i in range(1, 21)]
    require(len(records) == len(matches) == text.count("  - id: ") == len(keys) and
            set(records) == {f"{family}{num}" for family, num in keys}, "Registry shape changed")
    return [(family, num, *records[f"{family}{num}"]) for family, num in keys]


def registry_digest(records):
    lines = [f"{family}\t{num:02d}\t{name}\t{definition}" for family, num, name, definition in records]
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def check_registry(text, generated):
    records = registry_records(text)
    digest = registry_digest(records)
    # The digest is provenance in a comment. Verify the actual generated list too.
    require(re.findall(r"(?m)^`([a-f0-9]{64})`$", generated) == [digest],
            "Wolfram Base120 registry content digest")
    entries = [f"⟨.{family}, {i - 1}, {json.dumps(name, ensure_ascii=False)}⟩,"
               for family, i, name, _ in records]
    expected = ["import Base120.Lexicon", "namespace Base120",
                "def registryEntries : List Entry := [", *entries, "]", "end Base120"]
    code = identity.code_mask(generated, hide_literals=False)
    require([line.strip() for line in code.splitlines() if line.strip()] == expected,
            "Wolfram generated registry entries differ from Base120")
    return digest


def check_lexicon(text):
    order = ", ".join("." + x for x in ORDER)
    check_definitions(text, "Base120.Family", {
        "canonicalOrder": f"def canonicalOrder : List Family := [{order}]",
        "chainOrder": "def chainOrder : List Family := canonicalOrder",
    })


def check_shared_claims(exact):
    # These certificates prove exactly the linked statements, including their types.
    shared = {
        "b120-operator-count": ("the lexicon has 6 x 20 operators", "6 * 20", [
            {"statement": "Base120.operators.length = {value}", "proof": "Base120.operators_length"},
            {"statement": "Base120.registryEntries.length = {value}", "proof": "Base120.registry_length"},
        ]),
        "hexad-linear-orders": ("6! = 720. The default chain follows the canonical order.", "factorial(6)", [
            {"statement": "Base120.Family.canonicalOrder.length = 6 ∧ {value} = 720",
             "proof": "⟨Base120.Family.canonicalOrder_length, rfl⟩"},
        ]),
    }
    for cid, (title, expr, links) in shared.items():
        claim = exact[cid]
        require((claim["title"], claim["expr"], tuple(claim["base120"]), claim["lean_links"]) ==
                (title, expr, ORDER, links), f"Wolfram shared claim {cid}")


def wolfram(directory, agents, base120):
    vendor = directory / "lean/vendor"
    manifest = read(vendor / "PIN.json")
    prefix = "formal/base120"
    require(manifest["source_commit"] == agents[1] and manifest["source_path"] == prefix and
            manifest["source_repo"] == "hummbl-io/agents", "Wolfram source pin")
    upstream = tree(*agents, prefix)
    expected = {p[len(prefix) + 1:] for p in upstream}
    require(expected and manifest["files"].keys() == expected, "Wolfram vendor inventory")
    sources = {p.relative_to(vendor / prefix).as_posix() for p in (vendor / prefix).rglob("*.lean")
               if ".lake" not in p.parts}
    require(sources == {name for name in expected if name.endswith(".lean")}, "Unpinned Lean source")
    for name, digest in manifest["files"].items():
        data = blob(*agents, prefix + "/" + name)
        require(hashlib.sha256(data).hexdigest() == digest and
                lf(data) == lf((vendor / prefix / name).read_bytes()), f"Wolfram vendor {name}")
    registry = check_registry(lf(blob(*base120, REGISTRY)).decode(),
                              (vendor / prefix / "Base120/RegistryData.lean").read_text(encoding="utf-8"))
    check_lexicon((vendor / prefix / "Base120/Lexicon.lean").read_text(encoding="utf-8"))
    exact = index(read(directory / "claims/base120_core.json")["claims"], "id")
    real = index(read(directory / "claims/real_constants.json")["claims"], "id")
    require(not (exact.keys() & real.keys()), "Duplicate Wolfram claim IDs")
    check_shared_claims(exact)
    return {"vendor_files": len(expected), "registry_sha256": registry,
            "exact_claims": len(exact), "real_examples": len(real),
            "claims_with_local_lean_links": sum(bool(row.get("lean_links")) for row in exact.values())}


def downstream(args, rows):
    report = {"gyre": gyre(args.gyre, rows, args.base120),
              "wolfram": wolfram(args.wolfram, args.agents, args.base120)}
    for name, (src, dest) in FIXTURES.items():
        data = (ROOT / "tests/conformance/fixtures" / src).read_bytes()
        require(lf(data) == lf(blob(*getattr(args, name), dest)), f"{name} fixture {dest}")
        report[name] = dest
    report["inputs"] = {name: getattr(args, name)[1] for name in ("agents", "base120", *FIXTURES)}
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source-only", action="store_true", help="Check local sources and review baseline only")
    mode.add_argument("--show-inputs", action="store_true", help="Print candidate baseline for review only")
    parser.add_argument("--ledger", action="store_true", help="Include evidence rows in JSON output")
    for name in ("gyre", "wolfram"):
        parser.add_argument("--" + name, type=Path, help="Local working tree")
    for name in ("agents", "base120", *FIXTURES):
        parser.add_argument("--" + name, nargs=2, metavar=("REPOSITORY", "SHA"),
                            help="Local Git object store and full commit SHA")
    args = parser.parse_args(argv)
    missing = [k for k in ("gyre", "wolfram", "agents", "base120", *FIXTURES) if not getattr(args, k)]
    if not (args.source_only or args.show_inputs) and missing:
        parser.error("Full audit requires " + ", ".join(missing) + ". For source checks use --source-only.")
    rows = ledger()
    current = inputs()
    if args.show_inputs:
        print(json.dumps(current, sort_keys=True, indent=2))
        return 0
    delta = changed(read(ROOT / "research/downstream.json"), current)
    report = {"scope": "source-only" if args.source_only else "cross-repository",
              "review_required": delta, "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
              "formal_result": Counter(r["formal_result"] for r in rows.values()),
              "import_differences_excluding_init": sorted({r["module"] for r in rows.values()
                  if set(r["admission_imports"]) - {"Init"} != set(r["source_imports"]) - {"Init"}}),
              "semantic_review": Counter(r["semantic_review"] for r in rows.values())}
    if not args.source_only:
        report["checks"] = downstream(args, rows)
    if args.ledger:
        report["statements"] = rows
    print(json.dumps(report, sort_keys=True, indent=2))
    return int(bool(delta))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"Downstream check failed: {exc}")
