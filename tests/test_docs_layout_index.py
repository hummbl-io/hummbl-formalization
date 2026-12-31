"""Regression tests for the generated documentation index."""

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


CHECKER = Path(__file__).resolve().parents[1] / "scripts" / "docs-layout-check.py"


class DocsIndexTests(unittest.TestCase):
    def test_file_changes_do_not_stale_index_but_category_changes_do(self):
        with tempfile.TemporaryDirectory(prefix="docs-index-test-") as directory:
            root = Path(directory)
            script_dir = root / "scripts"
            script_dir.mkdir()
            checker = script_dir / CHECKER.name
            shutil.copyfile(CHECKER, checker)
            (root / ".docs-layout.json").write_text(
                json.dumps({"schema": "hummbl.docs-layout.v1"}),
                encoding="utf-8",
            )
            category = root / "docs" / "architecture"
            category.mkdir(parents=True)

            def run(mode):
                return subprocess.run(
                    [sys.executable, str(checker), mode],
                    cwd=root,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                )

            self.assertEqual(run("--apply").returncode, 0)
            index = root / "docs" / "README.md"
            initial = index.read_text(encoding="utf-8")
            self.assertNotIn(b"\r\n", index.read_bytes())
            self.assertIn("| Directory | Purpose |", initial)
            self.assertIn("| `architecture/` | specs, templates, option spaces, reference maps |", initial)
            self.assertNotIn("| Files |", initial)

            nested = category / "nested"
            nested.mkdir()
            (nested / "new.md").write_text("new\n", encoding="utf-8")
            self.assertEqual(run("--check").returncode, 0)
            self.assertEqual(run("--apply").returncode, 0)
            self.assertEqual(index.read_text(encoding="utf-8"), initial)

            extra = root / "docs" / "research"
            extra.mkdir()
            self.assertNotEqual(run("--check").returncode, 0)
            self.assertEqual(run("--apply").returncode, 0)
            self.assertIn("| `research/` | research notes and digests |", index.read_text(encoding="utf-8"))
            extra.rmdir()
            self.assertNotEqual(run("--check").returncode, 0)
            self.assertEqual(run("--apply").returncode, 0)
            self.assertEqual(index.read_text(encoding="utf-8"), initial)
            self.assertEqual(run("--check").returncode, 0)


if __name__ == "__main__":
    unittest.main()
