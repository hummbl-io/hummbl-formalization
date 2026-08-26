# hummbl_formalization

Lean 4 formalization proofs for HUMMBL governance frameworks.

## Overview

This repository contains machine-checked proofs in [Lean 4](https://lean-lang.org/)
that formalize key concepts from the HUMMBL governance framework, including
Ashby's Law of Requisite Variety and its duality with the Wissner-Gross
framework.

## Building

```bash
# Install elan (Lean version manager)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# Build the project
lake build

# Run the executable
lake exe hummbl_formalization
```

## License

Apache 2.0 — see [LICENSE](LICENSE).
