"""Check semantic examples against current source, including their local imports."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from scripts.seed_lab import admit


class BoundaryProofs(unittest.TestCase):
    """Subclasses specify a model and any Init-only dependencies in build order."""

    model: str
    category = "Semantics"
    dependencies: tuple[str, ...] = ()

    def check_lean(self, examples):
        self.assertEqual(admit.check_forbidden(examples, self.model), [])
        lean = os.environ.get("LEAN") or shutil.which("lean")
        if not lean:
            if os.environ.get("CI", "").lower() in ("1", "true", "yes"):
                self.fail(f"CI must run the {self.model} proofs with Lean")
            self.skipTest("Lean is unavailable")
        source_root = admit.ROOT / "HummblFormalization"
        module = source_root / "Base120" / self.category / f"{self.model}.lean"
        with tempfile.TemporaryDirectory() as folder:
            # Do not silently test against stale Lake build products.
            def check(*args, source=None):
                result = subprocess.run(
                    [lean, "-DwarningAsError=true", *args], cwd=admit.ROOT,
                    input=source, env=dict(os.environ, LEAN_PATH=folder),
                    capture_output=True, encoding="utf-8", timeout=120,
                )
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

            for name in self.dependencies:
                out = Path(folder, "HummblFormalization", name + ".olean")
                out.parent.mkdir(parents=True, exist_ok=True)
                check("-o", str(out), str(source_root / (name + ".lean")))
            check("--stdin", source=module.read_text(encoding="utf-8") + "\n" + examples)
