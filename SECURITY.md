# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in this project, please report it privately:

1. **Do not open a public GitHub issue.**
2. Go to [Security Advisories](https://github.com/hummbl-io/hummbl-formalization/security/advisories/new) and create a private security advisory.
3. Include a description of the vulnerability, steps to reproduce, and potential impact.

You will receive a response within 48 hours. If the vulnerability is confirmed, a fix will be prioritized and a security advisory will be published after the fix is deployed.

## Scope

This repository contains Lean 4 formalization proofs for HUMMBL governance frameworks. The security surface is minimal — this is a mathematical formalization project, not a production system. Vulnerabilities would be limited to:

- **Proof soundness errors** — if a proof incorrectly claims to verify a theorem
- **CI/workfile injection** — if a workflow file could be exploited to run arbitrary code on the self-hosted runner
- **Supply chain** — if `lake-manifest.json` references a compromised dependency

## License

Apache 2.0 — see [`LICENSE`](LICENSE).
