# Public repositories similar to this one

Date: 2026-12-25
Status: research note, not yet reviewed. Based on READMEs and repository metadata, not on
a review of anyone's Lean code. Nothing here is admitted.

## Why this note exists

To know which public projects are closest to this repository, what we could learn from
them, and which ones to read before describing any of our work as new.

**Short answer:** the closest match is `mbrcic/ai-safety-formalization-atlas`. No public repository was found that formalizes a set of thinking tools like Base120. This was a keyword search, so one could have been missed.

## Closest matches

Star counts were read from GitHub. Other figures are each project's own claims. We checked READMEs, file counts and contributor counts, and did not verify the projects' results.

| Repository | Stars | What we share | Main difference |
|---|---|---|---|
| [AI Safety Formalization Atlas](https://github.com/mbrcic/ai-safety-formalization-atlas) | 16 | Registry of claims, open questions, counterexamples, pinned versions, limits on what a proof means | Formalizes published results from many authors; 8 contributors |
| [DARM](https://github.com/Goblohan/darm-monitor) | 1 | Close to our governance modules: authority limits, evidence, not letting a small guarantee become a big claim | One focused theory with a paper draft; reports 1,645 theorems |
| [Ontodynamique](https://github.com/anthonyGosme/ontodynamiqueTheory) | 3 | One author putting their own framework into Lean | Starts from two axioms and tests predictions on real data |
| [LacanIR](https://github.com/1105623876/LacanIR) | 1 | Closest in spirit: aims to make a thinker's ideas "formally disputable" | Tests another thinker's ideas |
| [nonmathlib4](https://github.com/sparckix/nonmathlib4) | 1 | Non-mathematical subjects: finance, quorums, contracts | Its README says an automated system wrote the proofs |

Also seen, less close: `rravvenu-bot/Lean-PHI` and `superpeterlinkai-png/formalization-of-philosophical-arguments-public` (philosophical texts), and `structural-explainability/se-theory-structural-explainability`.

Large Lean projects resemble ours mainly in tooling. We already depend on `mathlib4`, `physlib` and `Foundation`. `google-deepmind/formal-conjectures` (1,573 stars) is a good model for recording open questions.

## What sets ours apart

- **Subject:** we formalize our own framework, including 120 thinking tools.
- **Gap:** those 120 modules are mostly placeholders. The README says so. The most distinctive part is also the least finished.

## Ideas to borrow

1. **From the Atlas, recommended first:** grade how closely each Lean statement matches the original claim. A proof can be correct and still not say what was meant. This would also show which Base120 modules have real content.
2. **From DARM:** a plain `LIMITATIONS.md`, and a check that every theorem named in a paper exists.
3. **From LacanIR:** a verdict table showing each claim, whether it held, and under what conditions.

Read DARM closely before calling our governance work new. See also
[the governance prior-art note](2026-12-19-prior-art-machine-checkable-governance.md).

These are suggestions. None has been adopted.

## Citation Gate Status

NOT TRIGGERED: external sources only. No local-model output was used.

## Verification receipt

- `gh search repos "<terms>" --limit 8 --sort stars`, with 12 searches: lean4 blueprint formalization; lean4 formal philosophy; formalization argument lean; autoformalization lean4; lean4 economics; lean4 game theory; lean4 AI safety formal; formal conjectures lean; lean4 ontology; computational metaphysics isabelle; lean4 systems theory; mental models formal.
- `gh api repos/<owner>/<repo>`, plus `/readme`, `/contributors` and `/git/trees/HEAD`, for eight candidates.
- Our side: `README.md` and `MISSION.md` in this repository at `25683a4`.

Versions when this note was saved:

| Repository | Commit | Date |
|---|---|---|
| 1105623876/LacanIR | b32c58830040 | 2026-12-20 |
| Goblohan/darm-monitor | cfac45e3144d | 2026-10-26 |
| anthonyGosme/ontodynamiqueTheory | 6832ac2e4548 | 2026-07-11 |
| google-deepmind/formal-conjectures | 573f52e92af7 | 2026-12-25 |
| mbrcic/ai-safety-formalization-atlas | 143fda519081 | 2026-12-25 |
| sparckix/nonmathlib4 | 6eeea82bf78e | 2026-07-07 |
