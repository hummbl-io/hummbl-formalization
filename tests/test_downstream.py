"""Public checks run under unittest discovery with no sibling checkouts or network."""
import contextlib
import io
import os
import shutil
import subprocess
import sys
import unittest
from unittest.mock import patch

from scripts import check_downstream as sync


class SourceContract(unittest.TestCase):
    def test_registered_sources(self):
        rows = sync.ledger()
        self.assertTrue(rows)
        for row in rows.values():
            self.assertIn(row["semantic_review"], {"accepted", "pending"})
            self.assertTrue(row["claim"]["text"])
            self.assertEqual(row["statement_identity"], sync.identity.VERSION)
            self.assertIsNone(row["computational_evidence"])

    def test_review_inputs(self):
        delta = sync.changed(sync.read(sync.ROOT / "research/downstream.json"), sync.inputs())
        self.assertFalse(delta, f"Review downstream changes for {delta}. "
                         "See docs/proposals/dependency-sync-2027.md before refreshing the baseline.")

    def test_missing_added_and_changed(self):
        self.assertEqual(sync.changed({"a": 1, "b": 2, "c": 3}, {"b": 2, "c": 4, "d": 5}),
                         ["a", "c", "d"])

    def test_no_implicit_partial_success(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            sync.main([])
        self.assertEqual(error.exception.code, 2)
        for ref in ("HEAD", "--help", "0" * 39, "Z" * 40):
            with self.assertRaises(ValueError):
                sync.revision(ref)

    def test_cycle_is_the_complete_qualified_definition(self):
        prefix = "namespace HummblFormalization.TransformationAlgebra\n"
        suffix = "\nend HummblFormalization.TransformationAlgebra"
        cycle = "def hexadCycle : Program := [HexadOp.P, HexadOp.IN, HexadOp.CO, HexadOp.DE, HexadOp.RE, HexadOp.SY]"
        swapped = cycle.replace("Op.CO, HexadOp.DE", "Op.DE, HexadOp.CO")
        decoy = f"namespace Other\n{cycle}\nend Other\n"
        sync.check_cycle(prefix + cycle + suffix)
        for wrong in (swapped, cycle + ".reverse", cycle + "\n  ++ [HexadOp.P]", "-- " + cycle,
                      decoy, decoy + swapped, cycle + "\n" + cycle):
            with self.assertRaisesRegex(ValueError, "SF-008"):
                sync.check_cycle(prefix + wrong + suffix)

    @unittest.skipUnless(os.environ.get("LEAN") or shutil.which("lean"), "Lean is unavailable")
    def test_kernel_checks_the_actual_hexad_cycle(self):
        # Membership and length remain true after a swap. Check the named constant itself.
        source = (sync.ROOT / sync.CYCLE).read_text(encoding="utf-8")
        query = ("\nexample : HummblFormalization.TransformationAlgebra.hexadCycle = "
                 "[.P, .IN, .CO, .DE, .RE, .SY] := rfl\n")
        proc = subprocess.run([os.environ.get("LEAN") or "lean", "--stdin"], cwd=sync.ROOT,
                              input=source + query, capture_output=True, encoding="utf-8", timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


class ConsumerFailures(unittest.TestCase):
    def test_multiline_signature_preserves_crlf_line_numbers(self):
        item = {"path": "X.lean", "text": "-- note\r\ntheorem good :\r\n  True := by trivial\r\n",
                "entries": [{"line": 2, "name": "good", "signature": "theorem good :\n  True",
                             "kind": "theorem", "id": "x"}]}
        self.assertIn("x", sync.library_entries(item))
        item["entries"][0]["signature"] = "theorem good :\n  False"
        with self.assertRaisesRegex(ValueError, "declaration line"):
            sync.library_entries(item)

    def test_active_signature_can_also_appear_in_a_comment(self):
        sig = "theorem good : True"
        item = {"path": "X.lean", "text": f"/- {sig} -/\n{sig} := by trivial\n-- {sig}\n",
                "entries": [{"line": 2, "name": "good", "signature": sig, "kind": "theorem", "id": "x"}]}
        self.assertIn("x", sync.library_entries(item))
        item["entries"][0]["line"] = 1
        with self.assertRaisesRegex(ValueError, "declaration line"):
            sync.library_entries(item)

    def test_another_namespace_cannot_take_a_shorter_signature(self):
        text = ("namespace X\ntheorem same : True := by trivial\nend X\n"
                "namespace Other\ntheorem same : True ∧ True := by constructor <;> trivial\nend Other\n")
        sig = sync.identity.declarations(text, "X.lean")["same"]
        registered = {"line": 2, "name": "same", "id": "x", "kind": "theorem", "signature": sig}
        other = {"line": 5, "name": "same"}
        item = {"path": "X.lean", "text": text, "entries": [registered, other]}
        self.assertIn("x", sync.library_entries(item))
        with self.assertRaisesRegex(ValueError, "declaration line"):
            sync.library_entries(dict(item, entries=[dict(other, line=2), dict(registered, line=5)]))
        with self.assertRaisesRegex(ValueError, "declaration line"):
            sync.library_entries(dict(item, text=text.replace("True ∧ True", "True")))

    def test_only_named_imports_may_precede_the_viewer_digest(self):
        digest = "a" * 64
        assignment = f'const digest = "{digest}";'
        sync.check_viewer_assignment('import { Link, Button } from "./a";\n' + assignment, "digest", digest)
        commented = ('import /* from "./a";\n' + assignment + '\n*/ { Link } from "./a";\n'
                     + assignment.replace(digest, "b" * 64))
        with self.assertRaisesRegex(ValueError, "viewer digest"):
            sync.check_viewer_assignment(commented, "digest", digest)

    def test_viewer_digest_after_padded_comments(self):
        digest = "a" * 64
        assignment = f'const digest = "{digest}";'
        preamble = "// note  \t\r\n" * 32 + 'import { Link } from "./a"; \t\r\n'
        sync.check_viewer_assignment(preamble + assignment, "digest", digest)
        stale = assignment.replace(digest, "b" * 64)
        with self.assertRaisesRegex(ValueError, "viewer digest"):
            sync.check_viewer_assignment("// note\n" * 32 + stale, "digest", digest)

        # Bound the failing match in a child so a regression cannot hang discovery.
        probe = """
import sys
import unittest
from scripts.check_downstream import check_viewer_assignment
with unittest.TestCase().assertRaisesRegex(ValueError, "viewer digest"):
    check_viewer_assignment(sys.stdin.read(), "digest", sys.argv[1])
"""
        proc = subprocess.run([sys.executable, "-B", "-c", probe, digest], cwd=sync.ROOT,
                              input=preamble + stale, capture_output=True, encoding="utf-8", timeout=15)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_inactive_or_stale_viewer_digest(self):
        digest = "d" * 64
        active = f'export const verificationDigest =\n "{digest}";'
        sync.check_viewer_assignment("// release\n" + active, "verificationDigest", digest)
        stale = active.replace(digest, "e" * 64)
        for code in ("// " + active, "/*\n" + active + "\n*/\n" + stale, stale + "\n// " + active,
                     "const text = " + repr(active) + ";"):
            with self.assertRaisesRegex(ValueError, "viewer digest"):
                sync.check_viewer_assignment(code, "verificationDigest", digest)

    def test_pin_inventory_and_license_bytes(self):
        names = {"HummblFormalization/Test.lean", "research/test/admitted.json",
                 "research/claims-index.json", "LICENSE-MIT"}
        pinned = dict.fromkeys(names, "a" * 40)
        rows = {"r": {"manifest": "research/test/admitted.json"}}
        with patch.object(sync, "modules", return_value={"HummblFormalization/Test.lean"}):
            self.assertEqual(sync.pin_paths(pinned, rows), sorted(names))
            for extra in ("HummblFormalization/Removed.lean", "research/removed/admitted.json"):
                with self.assertRaisesRegex(ValueError, "inventory"):
                    sync.pin_paths({**pinned, extra: "b" * 40}, rows)
            with self.assertRaisesRegex(ValueError, "inventory"):
                sync.pin_paths({k: v for k, v in pinned.items() if k != "LICENSE-MIT"}, rows)
            fake = b"".join(b"oid blob 1\n" + (b"y" if n == "LICENSE-MIT" else b"x") + b"\n"
                            for n in sorted(names))
            with patch.object(sync, "git", return_value=fake), patch.object(sync.Path, "read_bytes", return_value=b"x"):
                with self.assertRaisesRegex(ValueError, "LICENSE-MIT"):
                    sync.check_pin("a" * 40, pinned, rows)

    def test_full_wolfram_definitions(self):
        text = ("namespace Base120\nnamespace Family\n"
                "def canonicalOrder : List Family := [.P, .IN, .CO, .DE, .RE, .SY]\n"
                "def chainOrder : List Family := canonicalOrder\nend Family\nend Base120\n")
        sync.check_lexicon(text)
        for expr in ("canonicalOrder\nend", ".SY]\ndef"):
            with self.assertRaisesRegex(ValueError, "SF-008"):
                sync.check_lexicon(text.replace(expr, expr.replace("\n", ".reverse\n")))

    def test_wolfram_statement_and_proof_are_paired(self):
        exact = {
            "b120-operator-count": {
                "title": "the lexicon has 6 x 20 operators", "expr": "6 * 20", "base120": sync.ORDER,
                "lean_links": [{"statement": "Base120.operators.length = {value}",
                                "proof": "Base120.operators_length"},
                               {"statement": "Base120.registryEntries.length = {value}",
                                "proof": "Base120.registry_length"}]},
            "hexad-linear-orders": {
                "title": "6! = 720. The default chain follows the canonical order.",
                "expr": "factorial(6)", "base120": sync.ORDER,
                "lean_links": [{"statement": "Base120.Family.canonicalOrder.length = 6 ∧ {value} = 720",
                                "proof": "⟨Base120.Family.canonicalOrder_length, rfl⟩"}]},
        }
        sync.check_shared_claims(exact)
        for key, claim in exact.items():
            for change in ({"title": "two distinct orders"},
                           {"lean_links": [{"statement": "(0 : Nat) = 0", "proof": "rfl"}]},
                           {"lean_links": [{**claim["lean_links"][0], "proof": "rfl"}]}):
                with self.assertRaisesRegex(ValueError, key):
                    sync.check_shared_claims({**exact, key: {**claim, **change}})
    def test_unregistered_declaration_cannot_acquire_a_claim(self):
        entry = {"name": "a", "line": 2}
        item = {"path": "X.lean", "text": "-- theorem ignored\nlemma a : True := by trivial\n",
                "entries": [entry]}
        self.assertEqual(sync.library_entries(item), {})
        for entries in ([], [entry, entry], [dict(entry, line=1)], [dict(entry, result="proved")],
                        [dict(entry, claim="extra")], [dict(entry, name="b")]):
            with self.assertRaises(ValueError):
                sync.library_entries(dict(item, entries=entries))

    def test_room_and_library_cannot_promote_a_claim(self):
        common = dict(id="s1", name="theorem1", kind="theorem")
        row = dict(common, formal_result="unresolved", text="x", sha256="fingerprint",
                   bibliography_claim_id="c1", claim={"text": "bounded"})
        room = dict(common, formal_result="unresolved", text="x", sha256="fingerprint",
                    claim_id="c1", claim_text="bounded")
        library = dict(common, signature="x", result="unresolved", claim="bounded")
        for entry, is_room in ((room, True), (library, False)):
            sync.check_entries(row, entry, is_room)
            for field in entry:
                with self.assertRaisesRegex(ValueError, field):
                    sync.check_entries(row, {**entry, field: "forged"}, is_room)

    def test_room_binds_scope_attribution_and_review(self):
        path = "HummblFormalization/A.lean"
        commit = "a" * 40
        item = dict(room="a", room_name="A", scope_note="Limited", not_list=["General"],
                    source_path=path, module="HummblFormalization.A", statements=[],
                    source_url=f"https://github.com/{sync.REPO}/blob/{commit}/{path}",
                    toolchain="lean", semantic_review="pending", statement_identity="v2")
        scope = sync.hashlib.sha256(b'["a", "A", "Limited", ["General"]]').hexdigest()
        with patch.object(sync, "ROOM_SCOPE", {path: scope}), patch.object(sync, "ROOMS", {path}):
            sync.check_room(path, item, commit)
            for key in ("room", "room_name", "scope_note", "not_list", "module", "source_url"):
                with self.assertRaises(ValueError):
                    sync.check_room(path, {**item, key: "forged"}, commit)
            row = dict(module=path, admission_toolchain="lean", statement_identity="v2",
                       semantic_review="pending", semantic_review_ref=None, waiver=None)
            for key in ("semantic_review", "statement_identity", "toolchain", "waiver", "semantic_review_ref"):
                record = {**item, "statements": [{"id": "a"}], key: "changed"}
                with self.assertRaisesRegex(ValueError, "compiler" if key == "toolchain" else key):
                    sync.projections({"a": row}, [record], commit, room=True)

    def test_registry_requires_unique_codes(self):
        lines = [f"  - id: {family}{i}\n    name: Name\n    definition: Definition"
                 for family in sync.ORDER for i in range(1, 21)]
        def document(records):
            return ("schema_version: base120.schema.v1\ncanonical: true\nmodels:\n"
                    + "\n".join(records) + "\ngovernance:\n  freeze_status: FROZEN\n"
                    "  change_policy: GOVERNED_VERSION_BUMP_ONLY\n  hash_algorithm: SHA-256\n")

        text = document(lines)
        for malformed in (text + "models: []\n", "models: []\n" + text,
                          text.replace("Definition", "Definition # stale", 1),
                          text.replace("  - id: P2\n", "     \u00a0# next\n  - id: P2\n", 1),
                          text.replace("Name", '"Name"', 1), text.replace("Name", "off", 1),
                          text.replace("Definition", "Definition ", 1)):
            with self.assertRaises(ValueError):
                sync.registry_records(malformed)
        records = sync.registry_records(text)
        digest = sync.registry_digest(records)
        self.assertEqual(records, sync.registry_records(document(reversed(lines))))
        for bad in (lines[:-1], lines + [lines[-1]], lines[:-1] + [lines[0]],
                    [lines[0] + "\n      and overturned by later evidence", *lines[1:]]):
            with self.assertRaises(ValueError):
                sync.registry_records(document(bad))
        entries = "\n".join(f'  ⟨.{family}, {n - 1}, "Name"⟩,' for family, n, _, _ in records)
        generated = ('import Base120.Lexicon\n/-\n`' + digest + '`\n-/\nnamespace Base120\n'
                     'def registryEntries : List Entry := [\n' + entries + '\n]\nend Base120\n')
        self.assertEqual(sync.check_registry(text, generated), digest)
        with self.assertRaisesRegex(ValueError, "registry entries"):
            sync.check_registry(text, generated.replace('"Name"', '"Wrong"', 1))


if __name__ == "__main__":
    unittest.main()
