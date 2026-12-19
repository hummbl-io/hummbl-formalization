# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in this project, please report it privately:

1. **Do not open a public GitHub issue.**
2. Go to [Security Advisories](https://github.com/hummbl-io/hummbl-formalization/security/advisories/new) and create a private security advisory.
3. Include a description of the vulnerability, steps to reproduce, and potential impact.

You will receive a response within 48 hours. If the vulnerability is confirmed, a fix will be prioritized and a security advisory will be published after the fix is deployed.

## Scope

This repository contains Lean 4 formalizations of HUMMBL models. The security surface is minimal — this is a mathematical formalization project, not a production system. Vulnerabilities would be limited to:

- **Proof soundness errors** — if a proof incorrectly claims to verify a theorem
- **CI/workfile injection** — if a workflow file could be exploited to run arbitrary code on the self-hosted runner
- **Supply chain** — if `lake-manifest.json` references a compromised dependency

## CI isolation and publication gate

While the repository is private, CI uses self-hosted infrastructure and
skips fork pull requests. Once public, the Init-only Seed Lab job uses a
fresh GitHub-hosted Ubuntu runner for pushes and pull requests. The full
Mathlib build and external kernel jobs remain private-only; a green public
Seed Lab check does not claim those checks passed.

Before changing visibility:

- Remove repository-level self-hosted runners and exclude this repository
  from organization runner groups. Verify the effective access settings.
  A contributor can change workflow YAML, so job conditions alone do not
  isolate persistent infrastructure.
- Review all Git refs, issues, pull requests, comments, releases, artifacts,
  and Actions logs for private material. A clean credential scan does not
  establish that these surfaces are suitable for disclosure.
- Review repository and inherited Actions secrets, environments, and
  deployment integrations for their intended public contribution policy.
- Confirm the hosted Init-only job passes after the transition. Restore
  full-build and external-check coverage on isolated infrastructure before
  treating public CI as equivalent to the private verification suite.

## License

Dual-licensed under MIT OR Apache-2.0 — see [`LICENSE`](LICENSE), [`LICENSE-MIT`](LICENSE-MIT), and [`LICENSE-APACHE`](LICENSE-APACHE).
