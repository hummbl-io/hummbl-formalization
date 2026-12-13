# Developer Onboarding Guide — `hummbl-formalization`

Step-by-step local environment setup for `hummbl-formalization` (Lake package `hummbl_formalization` v0.1.0), tailored for **Windows (PowerShell)** with Linux/macOS notes where commands differ.

## Prerequisites

1. **Git 2.40+** — `winget install --id Git.Git -e`
2. **elan (Lean version manager, v4.2.4+)** — `winget install --id Lean.Elan -e` *(or download the checksum-verified release archive from `leanprover/elan`)*
3. **Python 3.11+** — `winget install --id Python.Python.3.13 -e` *(all verification scripts under `scripts/` are stdlib-only with zero `pip` dependencies)*
4. **Rust / Cargo (optional, for `nanoda` / `sokonanoda` external checkers)** — `winget install --id Rustlang.Rustup -e`
5. **Git Bash or WSL (optional, only for `scripts/seed_lab/build_lean4export.sh`)** — included with Git for Windows (`bash`)

## Setup Steps

### 1. Clone and enter the repository
```powershell
git clone https://github.com/hummbl-io/hummbl-formalization.git
cd hummbl-formalization
```

### 2. Install the exact pinned Lean toolchain
Do **not** substitute `stable` or whatever `elan default` resolves to. Always install the exact pin in `lean-toolchain` (`leanprover/lean4:v4.34.1`):
```powershell
$tc = (Get-Content .\lean-toolchain -Raw).Trim()
elan toolchain install $tc
elan show
```

### 3. Verify Python tooling (no virtualenv or pip install required)
Every gate script in `scripts/` uses Python's standard library only:
```powershell
python --version
```

### 4. Fast path — Build Init-only modules (skips compiling Mathlib)
Builds the seven Init-only `seedlab` CI targets (`SeedLab`, `Transformations`, `Basic`, `FieldCarrier`, `CriticalLineExhibit`, `TenableTheory`, `Base120`) plus the other three Init-only modules (`InversionExhibit`, `Base120.BondingRules`, `Tenable`). *(Note: on a fresh checkout, `lake` still resolves and fetches the package dependencies declared in `lakefile.toml` into `.lake/packages/`, but it does not compile Mathlib, Physlib, or Foundation.)*
```powershell
lake build HummblFormalization.SeedLab HummblFormalization.Transformations HummblFormalization.Basic HummblFormalization.FieldCarrier HummblFormalization.CriticalLineExhibit HummblFormalization.InversionExhibit HummblFormalization.Base120 HummblFormalization.Base120.BondingRules HummblFormalization.Tenable HummblFormalization.TenableTheory
```

### 5. Run the local verification gates
```powershell
python scripts/seed_lab/admit.py
python scripts/docs-layout-check.py --check
python scripts/check_pins.py
python scripts/seed_lab/coverage_check.py
python scripts/check_license.py
```
*(Use `python scripts/seed_lab/admit.py --static-only` before building `.olean` files to run forbidden-token, frozen-hash, negative-test, and `claims-index.json` checks without live `#print axioms`.)*

### 6. Full path — Fetch Mathlib cache and build the full library
Needed when working on `AshbyWissnerGross.lean`, `Linguistics/AgreementGrammar.lean`, `Logic/FoundationBridge.lean`, or `Physics/*`:
```powershell
# Download precompiled Mathlib oleans before building (avoids hours of local compilation)
lake exe cache get
lake build
```
After the full build, re-run `python scripts/seed_lab/admit.py` so live `#print axioms` verifies Mathlib-backed manifests (`AshbyWissnerGross`) too.

### 7. Optional — External kernel replay (`lean4export` + `leanchecker` / `nanoda`)
```bash
# Run in Git Bash / Linux / macOS
bash scripts/seed_lab/build_lean4export.sh
python scripts/seed_lab/external_check.py
```
Pass `--exporter <path>`, `--nanoda <path>`, or `--soundness` (when `.cache/external/arena-tests` is populated) to customize checker verification. `external_check.py` targets five modules (`SeedLab`, `Transformations`, `FieldCarrier`, `CriticalLineExhibit`, `AshbyWissnerGross`): after the Init-only fast path (Step 4) it verifies the four Init-only modules and explicitly reports `AshbyWissnerGross` as `SKIP` until the full Mathlib build (Step 6) has been run.

## Environment Variables & Git Conventions

- **`LAKE`** *(optional)*: Overrides the `lake` executable path used by `scripts/seed_lab/external_check.py` (defaults to `lake` on `PATH`).
- **`ELAN_TOOLCHAIN`** *(set automatically by `build_lean4export.sh`)*: Forces `lean4export` to build under the repo's pinned compiler rather than its own `lean-toolchain`.
- **Branches & commits**: Never commit directly to `main`; use Conventional Commits on feature/fix/docs branches (`feat/<agent>/<desc>`, `fix/<agent>/<desc>`, `docs/<agent>/<desc>`).

## Verify Setup Checklist (Expected Output)

The Init-only build at `d403897d` produced the following counts. Run the checks above to see current totals.

```text
DOCS LAYOUT OK: 4 document-class directories, index current
ADMIT OK: 185 frozen statements (120 Base120 modules), modules clean ...
```

*(Note: `lake exe hummbl_formalization` prints a banner only—its exit code `0` is **not** a proof audit or `sorry` check.)*

## Common Gotchas

- **Mathlib build takes hours:** Always run `lake exe cache get` before a full `lake build`, and reuse `.lake/` across runs. For Init-only work, pass explicit targets to `lake build`.
- **Toolchain mismatch (`v4.34.0-rc2` vs `v4.34.1`):** Lean `.olean` files are strictly compiler-version-specific. Always let `elan` resolve `lean-toolchain` (`leanprover/lean4:v4.34.1`). Historical `admitted.json` metadata may still record `"v4.34.0-rc2"`, while `admit.py` re-verifies statements and live axioms under the active pin (`research/PINS.md`).
- **Windows long paths during package fetch:** Enable Git long paths (`git config --global core.longpaths true`) before running a full `lake build`.
- **Adding a doc under `docs/` fails CI (`DOCS LAYOUT FAIL`):** Place docs inside a document-class subdirectory (`docs/architecture/`, `docs/protocols/`, `docs/research/`) and regenerate `docs/README.md` with `python scripts/docs-layout-check.py --apply`.
- **Mutating a frozen theorem fails `admit.py`:** Never edit a frozen theorem's text in place to weaken a claim or hide a refutation. Per `research/seed-lab/CONTRACT.md`, allocate a new candidate ID with `parent_ids`.
- **`AXIOM SKIP` on `AshbyWissnerGross` during Init-only runs:** Expected when Mathlib `.olean`s are not built locally; `admit.py` probes importability and logs skipped axiom stages explicitly.
