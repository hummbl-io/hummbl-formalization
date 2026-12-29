"""Boundary checks for four readings. The review decision stays with the reviewer."""

import os
import shutil
import subprocess
import unittest
from collections import Counter
from itertools import product

from scripts import check_downstream as sync


PILOT = sync.ROOT / "research/semantic-review-pilot-2027.md"
MANIFESTS = {
    "research/ashby-finite-variety/admitted.json",
    "research/critical-line-exhibit/admitted.json",
}


class ReviewPilot(unittest.TestCase):
    def test_review_quotes_each_current_claim_and_signature_digest(self):
        # Tie each example to the wording it challenges. A mismatch calls for
        # another reading, never a programmatic change to semantic_review.
        rows = [r for r in sync.ledger().values() if r["manifest"] in MANIFESTS]
        self.assertEqual({r["manifest"] for r in rows}, MANIFESTS)
        sections = PILOT.read_text(encoding="utf-8").split("\n### ")[1:]
        self.assertCountEqual([s.splitlines()[0] for s in sections], [r["id"] for r in rows])
        by_id = {s.splitlines()[0]: s.splitlines()[1:] for s in sections}
        for row in rows:
            with self.subTest(statement=row["id"]):
                lines = by_id[row["id"]]
                self.assertIn("> " + row["claim"]["text"], lines)
                self.assertIn(f"Signature SHA-256 `{row['sha256']}`", lines)

    def test_small_maps_including_empty_domains(self):
        # Count actual maps, not just pairs of cardinalities. When d > 0
        # and k = 0 there is no map to test and no concrete collision.
        counts = Counter()
        for d, k in product(range(4), repeat=2):
            for table in product(range(k), repeat=d):
                injective = len(set(table)) == d
                counts["maps"] += 1
                counts["injective"] += injective
                if k < d:
                    self.assertFalse(injective, (d, k, table))
                    counts["undersized"] += 1
                if d == k:
                    counts["equal and injective"] += injective
        self.assertEqual(counts, {"maps": 60, "injective": 24, "undersized": 10,
                                  "equal and injective": 10})

    def test_success_and_separation_are_different(self):
        # Rows are disturbances. A true cell means this action succeeds.
        def separates_target(table):
            return all(sum(column) <= 1 for column in zip(*table, strict=True))

        counts = Counter()
        for k in (1, 2):
            for cells in product((False, True), repeat=2 * k):
                table = (cells[:k], cells[k:])
                separated = separates_target(table)
                for a, b in product(range(k), repeat=2):
                    success = table[0][a] and table[1][b]
                    counts[k, separated, success] += 1
                    if separated and success:
                        self.assertNotEqual(a, b)
        self.assertEqual(counts[1, False, True], 1)
        self.assertEqual(counts[1, True, False], 3)  # Includes the all-false table.
        self.assertEqual(counts[1, True, True], 0)
        self.assertEqual(counts[2, True, False], 34)
        self.assertEqual(counts[2, True, True], 2)

        # Each action succeeds once but gives the same failure twice.
        diagonal = [[i == a for a in range(3)] for i in range(3)]
        self.assertTrue(separates_target(diagonal))
        self.assertTrue(all(diagonal[i][i] for i in range(3)))
        self.assertEqual(diagonal[1][0], diagonal[2][0])

    def check_lean(self, module, examples):
        lean = os.environ.get("LEAN") or shutil.which("lean")
        if not lean:
            self.skipTest("Lean is unavailable")
        source = (sync.ROOT / "HummblFormalization" / f"{module}.lean").read_text(encoding="utf-8")
        proc = subprocess.run(
            [os.environ.get("LEAN") or "lean", "-DwarningAsError=true", "--stdin"],
            cwd=sync.ROOT, input=source + f"\nopen HummblFormalization.{module}\n" + examples,
            capture_output=True, encoding="utf-8", timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_finite_bound_includes_equality(self):
        self.check_lean("AshbyFiniteVariety", """
example : ∃ i j : Fin 2, i ≠ j ∧ (0 : Fin 1) = 0 :=
  fin_pigeonhole (d := 2) (k := 1) (by decide) (fun _ => 0)

-- Equality is possible for every finite size, including zero.
example (d : Nat) : d ≤ d :=
  requisite_variety_lower_bound (fun i : Fin d => i) (fun _ _ h => h)
""")

    def test_exact_endpoint_and_replay(self):
        self.check_lean("CriticalLineExhibit", """
-- Left projection is associative. It does not commute.
example : endpoint (fun a _ => a) 0 literal () [1, 2] ≠
          endpoint (fun a _ => a) 0 literal () [2, 1] := by decide

-- This operation commutes but fails associativity.
def twiceSum (a b : Int) : Int := 2 * (a + b)
example (a b : Int) : twiceSum a b = twiceSum b a := by
  unfold twiceSum
  rw [Int.add_comm a b]
example : endpoint twiceSum 0 literal () [1, 2] = 10 ∧
          endpoint twiceSum 0 literal () [2, 1] = 8 := by decide

-- The same set with a different multiplicity is not a permutation.
example : endpoint (· + ·) 0 literal () [1, 1, 2] ≠
          endpoint (· + ·) 0 literal () [1, 2] := by decide

-- The admitted witness shows a path can change. It need not change.
example : replay (· + ·) 0 literal () [3, -1] ≠
          replay (· + ·) 0 literal () [-1, 3] := by decide
example : replay (· + ·) (0 : Int) (fun _ _ => 1) () [1, 2] = [0, 1, 2] ∧
          replay (· + ·) (0 : Int) (fun _ _ => 1) () [2, 1] = [0, 1, 2] := by decide
""")
