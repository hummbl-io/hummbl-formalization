# Security Policy

## Reporting a Vulnerability

Email [reuben@hummbl.io](mailto:reuben@hummbl.io) privately, following the
[HUMMBL security policy](https://github.com/hummbl-io/.github/blob/main/SECURITY.md).
**Do not post the report in a public issue, pull request, or discussion.**

Include the affected revision or release if known, a description, steps to
reproduce the issue, and the potential impact. Redact credentials and personal
data from examples and logs.

Expect an initial response within 48 hours. If we confirm a vulnerability,
we will prioritize a fix and publish a security advisory after deploying it.

## Scope

We welcome reports about the integrity of the Lean 4 proofs and the tools
used to check them. Examples include

- proof checks that incorrectly report a theorem as verified,
- unintended execution in a CI workflow, and
- compromised dependencies or build artifacts.

## CI coverage

The [Lean Action CI workflow](.github/workflows/lean_action_ci.yml) defines
three jobs for this public repository. Seed Lab (Init-only) and the external
kernel check use GitHub-hosted Ubuntu runners. The full build, including
Mathlib, requests a self-hosted Linux runner.

Check each job's result for the revision under review. The full build and
external kernel check report their results separately from Seed Lab.

## CI isolation and publication gate

Complete these checks before changing repository visibility.

- Remove repository-level self-hosted runners and exclude this repository
  from organization runner groups. Verify the effective access settings.
  A contributor can change workflow YAML, so job conditions alone do not
  isolate persistent infrastructure.
- Review all Git refs, issues, pull requests, comments, releases, artifacts,
  and Actions logs for private material. A clean credential scan does not
  establish that these surfaces are suitable for disclosure.
- Review repository and inherited Actions secrets, environments, and
  deployment integrations for their intended public contribution policy.

After a visibility change, confirm that all three jobs pass on isolated
infrastructure before claiming equivalent verification coverage.

## License

Dual-licensed under MIT OR Apache-2.0 — see [`LICENSE`](LICENSE), [`LICENSE-MIT`](LICENSE-MIT), and [`LICENSE-APACHE`](LICENSE-APACHE).
