# hummbl_formalization

Lean 4 formalization of preliminary results toward the HUMMBL
governance framework's Ashby-Wissner-Gross connection.

## Honest scope

This repository contains machine-checked proofs in [Lean 4](https://lean-lang.org/)
that formalize **building blocks** toward the HUMMBL doctrine's claim
that Ashby's Law of Requisite Variety and Wissner-Gross's causal
entropic principle are "dual statements."

**What is actually proven:**

1. **Ashby's Law (simple form)** — if a regulator counters a
   disturbance, the target is in the regulator's range. This is a
   building block, not the full requisite-variety theorem.
2. **Path entropy monotonicity** — log is monotone on positive
   naturals. More paths → higher entropy. A property of the log
   function, not specific to Wissner-Gross's dynamics.
3. **Log-order isomorphism on positive naturals** — for v₁, v₂ ≥ 1,
   v₁ ≥ v₂ ↔ log(v₁) ≥ log(v₂). A generic fact about log's
   order-embedding property, not yet a bridge between Ashby's
   cybernetic structures and Wissner-Gross's dynamical structures.
4. **Governance reduces path entropy** — constraining path count
   reduces entropy (monotonicity applied in reverse).
5. **Governance preserves non-negative entropy** — a constrained
   system with ≥1 path still has entropy ≥ 0.

**What is NOT proven (honest gaps):**

- The full Ashby-Wissner-Gross duality. The `log_order_iso_on_pos_nat`
  theorem proves a generic fact about log. A genuine duality would
  require a shared underlying object connecting Ashby's variety
  (Fintype.card of a regulator's state space) to Wissner-Gross's path
  count (cardinality of paths in a dynamical system). This connection
  is future work.
- The HUMMBL governance complementarity thesis (that governance is
  necessary for goal-directed action). The theorems prove
  monotonicity and positivity, not necessity or trade-off.
- Wissner-Gross's causal entropic force (F = T_c ∇S_c), the causal
  horizon τ, or the dynamical content of the 2013 paper.
  `causalPathEntropy` is "log of a count" — the thinnest possible
  slice of the theory.
- The full Ashby pigeonhole theorem (cardinality argument).
  `ashby_law_simple` does not use `variety` (Fintype.card).

The .lean source files contain these honest scope statements
inline. See `HummblFormalization/AshbyWissnerGross.lean` for the
full self-critical documentation.

## Building

```bash
# Install elan (Lean version manager)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y

# Build the project
lake build

# Run the executable
lake exe hummbl_formalization
```

## Sources

- Ashby, W. R. (1956). *An Introduction to Cybernetics*. Chapman & Hall.
  §11/5: "only variety can absorb variety"
- Wissner-Gross & Freer (2013). Causal Entropic Forces.
  *Phys. Rev. Lett.* 110, 168702.
- HUMMBL doctrine: foundations/WISSNER_GROSS.md
  "Ashby and Wissner-Gross are the dual statements"

## License

Apache 2.0 — see [LICENSE](LICENSE).
