# Prior art: machine-checkable governance claims and tamper-evident proof artifacts

Date: 2026-12-19
Status: research note — desk survey, abstracts and landing pages only; full texts not yet
verified except where noted. Treat all benchmark claims in cited preprints as unpeer-reviewed.

## Why this note exists

Statement-identity v0.2 binds admitted formal statements to SHA-256 digests of their exact
source text so post-review drift is detectable. Before citing this design externally we need
to know what prior art exists. Finding: the design is an instance of an emerging 2025-2026
consensus pattern, not an exotic invention. That is validation of the approach and a warning:
generalized versions are being built elsewhere, so differentiation must be precise.

## Tamper-evident proof artifacts (nearest prior art)

### Theorem Notary (nearest)

Zenodo preprint: https://zenodo.org/records/22661298/files/Theorem_Notary.pdf

A "glass-box" protocol for publishing and reusing kernel-checked Lean theorems. Certificates
bind each theorem to its exact statement, assumptions, proof dependencies, and foundational
axioms; provider signatures record provenance; receiving projects retain authenticated records
of their own checks. The evaluation explicitly includes attempted statement substitution,
concealment of dependencies, and forgery of prior checking results. Of these axes,
statement-identity covers only the first: digest pinning detects substitution of reviewed
statement text, but authenticates neither proof dependencies nor prior checking records.
Reference implementation targets Lean.

Overlap: exact-statement binding, substitution resistance, reuse across independent projects.
Difference (unverified pending full read): Theorem Notary certifies theorem *reuse* across
projects; statement-identity is an admission gate on drift *within* one repository's review
pipeline. They compose rather than compete.

### thsis.org proof log

https://thsis.org/docs/raw/proof-log

A Certificate Transparency-style (RFC 9162) append-only transparency log for proofs. Entries
record the SHA-256 of the exact statement text, proof file hash, commit, toolchain, and what
the proof rests on; entries are Merkle leaves under signed checkpoints, with inclusion and
consistency proofs exposed over HTTP. Structurally the same idea as digest manifests, one
maturity level up: public verifiability by third parties who never trusted the operator.

### IETF draft: MVPS Proof Envelope

https://datatracker.ietf.org/doc/draft-melegassi-ippm-mvps-proof-envelope/

Canonicalized (RFC 8785) manifest listing theorem identifiers plus SHA-256 digests of proof
documents, validator scripts, and numerical receipts, aggregated under a Merkle root. Notable
for stating in normative language the honesty caveat this project already uses: "The envelope
does NOT cryptographically prove the listed theorems... The envelope makes the CHOICE OF PROOF
ARTIFACTS tamper-evident." Tamper evidence about artifact choice is not proof of correctness —
the same scope limit that applies to statement-identity digests.

### HashMath

https://github.com/SamuelSchlesinger/HashMath

Proof of concept: theorems identified by content hash rather than name, dependencies tracked
as a Merkle DAG down to axioms. Self-described as unaudited and not correctness-critical.
Included as the logical conclusion of the content-addressing pattern, not as usable prior art.

## Machine-checkable AI governance (adjacent, 2025-2026)

### TAP — Trustworthy Agentic Plugin (most adjacent)

arXiv:2612.19882 (12 Dec 2026). Read in full HTML form for this note.

Institutions state Standard Operating Procedures as formal contracts in Lean 4. A coding agent
develops a guard with a machine-checked proof that it admits exactly the compliant tool calls,
translated into a harness plugin validated by differential testing. The plugin acts as a
reference monitor: every tool call is checked before execution. The provable-compliance
guarantee applies to the Lean guard; the runtime guarantee additionally depends on the
TypeScript plugin faithfully matching that guard, for which differential testing is
empirical evidence, not a proof — the paper does not claim translation correctness on
every input. Reported results on 680 held-out tasks
across seven SOPBench domains: 100% constraint satisfaction; average compliant task completion
rising from 56.2% to 85.2% (DeepSeek-V4.1-Flash) and 56.5% to 80.4% (Qwen4-35B-A3B). Closes
with a call for official formal versions of laws published by the authorities that enact them.

What TAP does not cover, by its own admission or silence:

1. Authoring fidelity: "who confirms that the formal rules mean what the legal text means?"
   TAP defers this to institutions (for SOPs) or authorities (for laws). It is the open
   semantic-fidelity gap, not a solved layer.
2. Statement drift after review: partially covered in TAP's vision, weaker in its
   implementation than this note's first correction stated (see correction log). In the
   implemented SOP pipeline, contracts are human-audited and published locked — a procedural
   control, not a cryptographic one. The stronger binding language ("the certificate names
   the exact version of the rule it covers; a new rule needs a new proof") appears in
   Section 4's future vision of official formal laws, not in the description of the
   implemented system. What TAP does not specify in either layer: cryptographic digest
   binding of the exact contract text, per-statement granularity, or an admission gate
   inside a git review pipeline.
3. Claim-level governance algebra: TAP verifies harness enforcement of behavioral rules, not
   algebraic properties of governance claim systems.

Differentiation in one sentence: TAP proves the harness enforces the rules and envisions
versioned certificates at contract granularity; statement-identity binds exact statement text
cryptographically at admission time inside the review pipeline, and the formalization waves
here prove properties of the governance algebra rather than of a runtime monitor. The overlap
is closer than the first version of this note claimed, thinner than the second.

## Correction log

2026-12-19 (same day, before merge): the first commit of this note asserted that in TAP
"nothing binds the *reviewed* contract text to a tamper-evident identity" and described the
paper as "read in full" when sections 2.2-4 had at that point only been read in part. Both
defects were caught by re-reading the paper against the published claims before merge. TAP in
fact uses human-audited locked contracts and certificate version binding ("the certificate
names the exact version of the rule it covers; a new rule needs a new proof"). The corrected
text above reflects a complete read. Lesson recorded here rather than silently fixed: absence
claims about a paper require reading the whole paper first.

2026-12-19 (second correction, prompted by reviewer findings on the pull request): the first
correction itself overclaimed. The certificate version-binding quote comes from Section 4's
future vision of official formal laws, not from the implemented SOP pipeline of Section 2.3;
and the runtime compliance guarantee was stated without noting it depends on the unproven
faithfulness of the plugin translation. Both fixed above. Lesson: when correcting an overclaim,
verify the replacement claim's provenance with the same rigor — a correction is itself a claim.

### Policy-to-Tests (P2T)

arXiv:2512.04408. LLM pipeline converting natural-language policy prose into executable rules
in a compact DSL (hazards, scope, conditions, exceptions, required evidence). Complementary:
P2T attacks the authoring side that TAP explicitly leaves open; it carries no formal guarantee
on translation correctness.

### FORGE

arXiv:2602.16708. Datalog runtime policy enforcement over event graphs with formal monitoring
guarantees. Honestly scoped: correctness of the policy itself is "a separate authoring
obligation" — the gap proof-checked authoring layers address.

### Machine-checkable compliance for AGI governance

https://doi.org/10.3390/aisoc1020007. LegalRuleML-compatible machine-checkable norms with
evidence-linked indicators, mapped to ISO/IEC 42001:2023 and the EU AI Act. Documentation-level
compliance rather than proof-level, but relevant for regulator-facing framing.

## Landscape position

| Layer | Who covers it | Gap status |
| --- | --- | --- |
| Runtime enforcement of behavioral rules | TAP (proved guard plus empirically tested plugin), FORGE (Datalog monitor) | active research, strongest competition |
| Policy prose to formal rules | P2T, manual authoring | open; no formal fidelity guarantee anywhere |
| Theorem reuse across projects | Theorem Notary | covered for Lean, preprint stage |
| Public transparency of proof artifacts | thsis.org proof log, MVPS envelope | covered in design, early deployment |
| Drift detection on reviewed statements | this project (statement-identity v0.2); partial overlap: TAP certificate version binding at contract granularity | no direct competitor found at per-statement admission-gate granularity in this survey |
| Algebraic properties of governance claims | this project (formalization waves) | no direct competitor found in this survey |

The "no direct competitor found" rows are survey-limited: absence of evidence in a one-pass
desk search, not evidence of absence. Repeat before any external claim of novelty. Note that
the drift-detection row was narrowed after the TAP correction: TAP's certificate version
binding is adjacent coverage at coarse granularity, so the precise claim is per-statement
admission-gate granularity, not drift detection generally.

## Implications

1. Cite Theorem Notary, the MVPS envelope draft, and TAP in any external writing about
   statement-identity. Uncited overlap would be discoverable and would look careless.
2. The convergence itself is evidence for the design, with a scope caveat: the systems
   described here each implement subsets of the pattern (exact-text hashing, Merkle
   aggregation, kernel checking) rather than the full triple — thsis.org and MVPS carry the
   hashing and Merkle layers, Theorem Notary the exact-statement and kernel layers. The
   convergence is on direction, not on any single complete design.
3. The defensible niche is the composition: drift-evident claim identity plus proved governance
   algebra plus enforcement-layer integration (where TAP/FORGE live), not any single layer.
