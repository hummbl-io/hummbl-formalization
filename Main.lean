import HummblFormalization

/-- Banner only. Not a sorry-audit and not a verification receipt.
    Init-only check: `lake build HummblFormalization.SeedLab` and
    `python scripts/seed_lab/admit.py`. Mathlib modules: see
    `research/MATHLIB_POLICY.md`. -/
def main : IO Unit := do
  IO.println "hummbl-formalization — Lean 4 library banner (not a proof receipt)"
  IO.println "Init-only: lake build HummblFormalization.SeedLab && python scripts/seed_lab/admit.py"
  IO.println "Mathlib modules are a separate target; this executable does not audit sorry."
