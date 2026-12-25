# Base120 model semantics: prior art and a six-model pilot

Date: 2026-12-23
Status: research note, corrected 2026-12-24 after two non-author reviews (agy and devin, both
"adopt with edits" on PR #113). The corrections are listed at the end of section 6. The pilot
Lean was built in a scratch project, not in this repository. Nothing here is admitted.
State read: this repository at `40516cc` (main); the private Base120 repository
(`hummbl-io/base120`) at `98a8c99` (main). The Base120 files cited are byte-identical at
`640ea36`, where they were first read.

## Why this note exists

All 120 `HummblFormalization/Base120_*.lean` files in this repository are stubs. Each says
"Scope: stub" and proves one theorem: its two constructors differ. The aggregator
`HummblFormalization/Base120.lean` says the stubs are "not a model of the named heuristic".
The claims index describes them honestly, and all 120 admission manifests have
`semantic_review: "pending"`. (Counted at `40516cc`: 120 stub files, each with exactly one
theorem, all of the form `base ≠ transformed`; 120 manifests, all pending.)

That leaves the mission open. MISSION.md says a contribution that "Moves a HUMMBL thesis
from prose into Lean names without a theorem" does not serve it. The breadth-wave protocol
(`docs/protocols/BASE120_REVIEW_PROTOCOL.md`) says the deepening of specific models "is
reserved for subsequent implementation waves". No rule yet says what a deepened model must
prove.

This note asks two questions:

1. When others gave formal meaning to a catalogue of heuristics or patterns, what did they
   prove?
2. What should one model per family (P, IN, CO, DE, RE, SY) prove here?

## Summary

- The results surveyed here are conditional. Each says when a heuristic works, what it
  costs, or where it fails, and the strongest pair a success theorem with a limit.
- Each Base120 operator already has both halves in prose. Its steps are a procedure: the
  success side. Its pitfalls name failure modes: the limit side.
- The pilot does this for six models, one per family: P15, IN8, CO1, DE1, RE1 and SY7. IN8's
  file also binds IN6 to results already on main and adds one IN6 theorem, so seven models
  are touched in all. The pilot's 60 theorems, helper lemmas included, build with Lean 4.34.1
  (this repository's pinned toolchain) against this repository's `Logic` and
  `RecursionExhibit` modules, with no `sorry` and no warnings. The only axioms used are
  `propext` and `Quot.sound`.
- Several results sharpen the Base120 text. For example, IN8 calls contraposition a "logical
  equivalence". In this repository's minimal logic only one direction holds; the other needs
  classical logic. The direction IN8's own procedure uses is the one that holds.
- Proposed: an eight-point acceptance rule for deepened models (section 3) and a follow-up
  PR per pilot model (section 7).

## 1. What exists today

### Stubs

`HummblFormalization/Base120_CO1.lean` is typical:

```lean
inductive CO1Concept where
  | base
  | transformed
  deriving DecidableEq

theorem CO1_is_defined : CO1Concept.base ≠ CO1Concept.transformed := by
  decide
```

### Results on main that bear on a model but are not linked to it

Module paths in this note are relative to `HummblFormalization/` unless they start with
another top-level folder.

| Model | Result | Module | What it shows |
|---|---|---|---|
| IN6 Inverse/Proof by Contradiction | `dne_not_derivable`, `dne_bool_valid` | `Logic/MinimalLogic.lean` | `¬¬p → p` holds classically but is not derivable in minimal logic |
| IN8 Contrapositive Reasoning | `contraposition` | `Logic/IntuitionisticTheorems.lean` | `(p → q) → (¬q → ¬p)` is derivable |
| SY4 Requisite Variety | pigeonhole form of Ashby's law | `AshbyFiniteVariety.lean` | its header calls it an "Init-only Lean 4 proof of Ashby's Law of Requisite Variety" |
| DE1, RE1 (termination) | `measure_converges` | `RecursionExhibit.lean` | an iteration reaches a fixed point within `μ x` steps under a strictly decreasing measure |

The stubs do not refer to these modules.

### Family-level and exhibit work

- `Base120/PipelineAlgebra.lean` (#110) works at the family level. It says it is "Not
  operator-level semantics inside the 20 models per family (e.g. P1–P20)."
- `InversionExhibit.lean` says it is "not the IN1 "Subtractive Thinking" heuristic".
- Open PR #81 (Wave 1, head `d8ad43d`) adds exhibits that name P18, CO5, DE2, DE3, DE12, DE17,
  DE20, SY2, SY3, SY4, SY6 and SY8. Its mentions of CO1, DE1, P1 and SY1 are range ends in
  disclaimers such as "Not the full Base120 CO1–CO20 cognitive heuristic catalog".
- Open PRs #82 and #84 name no Base120 model in their Lean files.

This map covers the modules named above. It is not a pass over every module, so more latent
content may exist (open question 1).

### Earlier fleet note

`docs/research/2026-11-11_hummbl-formalization.md` in the private `hummbl-io/agents`
repository (`DEEP-DIVE-2026-11-11-HUMMBL-FORMALIZATION-11`, draft) surveys this repository.
It does not survey prior art on formalizing heuristics, so this note does not repeat it.

## 2. How others gave heuristics a formal meaning

| Pattern | Example | What was proved |
|---|---|---|
| Exact on a characterized class | Greedy algorithms and matroids: Edmonds (1971); Isabelle/HOL formalization by Abdulaziz et al. (2025) | For every nonnegative cost function, the greedy algorithm finds an optimum exactly on matroids. The formalization paper: "matroids can be fully characterised by the greedy algorithm". |
| Valid exactly under a structural condition | Gibbons (1996), the third homomorphism theorem | "a function on lists that can be computed both from left to right and from right to left is necessarily a list homomorphism", so divide and conquer can compute it |
| Principles that cannot all hold | Arrow's theorem in Isabelle/HOL: Nipkow (2009) | Formal proofs of the impossibility. The paper also says "Lacunae found in the literature are discussed." |
| A heuristic, priced | Proof planning: Bundy (2002) | Searching among proof methods "dramatically reduces the amount of search but at the cost of completeness" |
| Heuristics as checkable predicates | LiFtEr: Nagashima (2019) | An interpreter "mechanically checks if a given application of induction tool matches the heuristics" |
| A procedure correct on a class | Backward induction in Coq: Vestergaard (2006); Le Roux (2007) | Le Roux reports that Vestergaard "formalised part of Kuhn's result with the proof assistant Coq", for "the subclass of games represented by binary trees and whose payoffs range over the natural numbers" |
| No unconditional advantage | No free lunch: Wolpert and Macready (1997) | "for any algorithm, any elevated performance over one class of problems is offset by performance over another class" |
| Named failure modes | Local search: Papadimitriou and Steiglitz (1977). Lock-in: Arthur (1989). Causation: Halpern (2016) | Unless P = NP, local search for the travelling salesman problem with polynomial time per iteration will "generate solutions arbitrarily far from the optimal". Under increasing returns, adoption "can become locked-in, by 'random' historical events, to a technological path that is not necessarily efficient". A case of overdetermination "cannot be handled by the simple but-for definition used in the law". |

What carries over:

1. The conditions are the content. "Greedy is optimal" is false. "Greedy is optimal for every
   nonnegative cost function exactly on matroids" is a theorem.
2. A success result and a limit result together say more than either alone.
3. Formalizing prose finds gaps in it. Nipkow discusses lacunae in the literature. The pilot
   found places where the Base120 text says more, or less, than its procedure needs
   (section 5).
4. Some results price a heuristic instead of praising it (Bundy; Wolpert and Macready).
   Base120's pitfalls are the natural home for such results.

## 3. Proposed acceptance rule for a deepened model

A deepened Base120 model should have:

1. **Binding.** The registry definition and the operator steps and pitfalls it uses, cited
   by commit and blob hash.
2. **Carrier.** A typed structure with an operation on it, not a two-constructor enum.
3. **Success theorem.** Under stated hypotheses, the procedure achieves its aim. The
   hypotheses must not restate the conclusion. MISSION.md rules out "unused hypotheses, or
   tautologies" that "look like results", so a theorem that only unpacks its own hypothesis
   does not count.
4. **Limit.** A theorem or a concrete counterexample showing failure outside those
   hypotheses.
5. **Needed hypotheses.** For each main hypothesis of the success theorem, an instance
   without it where the conclusion fails.
6. **Scope.** A "What this is not" section that names the simplifications and leaves
   empirical questions open.
7. **Admission.** Everything `research/seed-lab/CONTRACT.md` asks of a frozen statement:
   - a new candidate whose `parent_ids` point at the stub statement (Claim freeze). The stub
     and its admitted statement stay unchanged;
   - an identity hash by `statement-identity.v0.2`;
   - a `bibliography_claim_id` that resolves to prose in `research/claims-index.json`. `TBD`
     is rejected;
   - an `axioms` field equal to what a live `#print axioms` reports, with no `sorryAx`;
   - a `semantic_review` that stays `pending` until a non-author review. Fleet practice adds a
     reviewer of a different model lineage.
8. **No benefit claim.** The theorems are about a formal reading, not about whether the
   model improves decisions.

This is a proposal. If it is accepted, it belongs in `docs/protocols/`, beside the
breadth-wave protocol.

## 4. The six-model pilot

**Selection.** One model per family. None is covered on main or in an open PR. Each builds
with Init plus this repository's `Logic` and `RecursionExhibit` modules. Each has an
operator pitfall that can become a theorem.

**Binding.** Definitions are quoted from the public Base120 site
(<https://hummbl-base120.pages.dev/>, checked 2026-12-23). The operator steps and pitfalls
are in the private Base120 repository and are not on that site. This note paraphrases them
and cites them by blob hash, so reviewers with access can check each reading.

| Covers | File in `hummbl-io/base120` | Git blob |
|---|---|---|
| all definitions (registry v1.0.0) | `Base120_Canonical_Model_Registry.yaml` | `5c2634e2fff76ccd6e6d5b7ca54d680e6750c7a0` |
| P15 | `base120/operators/p/p15.py` | `6242fc2ed998d3bea238c5db0bd67c75fb8fa8be` |
| IN6 | `base120/operators/inv/in6.py` | `9b36c2b3d00f7e69e64b1f495cf4ec9f85e8806f` |
| IN8 | `base120/operators/inv/in8.py` | `1fec18afb98b20deec3037c4d2e8fdd689063c32` |
| CO1 | `base120/operators/co/co1.py` | `355db8b3c938756e1a0ce7fce62aef431afa0f09` |
| DE1 | `base120/operators/de/de1.py` | `e5d24c3ab5aee466a71ad8a44cc47bba40617698` |
| RE1 | `base120/operators/re/re1.py` | `71d781fdc2b137995e5496d66f4fcdda8c421e1c` |
| SY7 | `base120/operators/sy/sy7.py` | `c89178a94f200e4b6b3e4b2f0e7708025b7672fd` |

Theorem names below are from the scratch files in Appendix B.

### P15 Assumption Surfacing (Perspective)

Definition: "Explicitly identify and document beliefs underlying plans or models".

**Reading.** A plan is a list of premises `Γ` with a conclusion `φ`, in this repository's
`Logic` calculus. An assumption `a` is load-bearing when `Γ` derives `φ` and `Γ` without `a`
does not. This tracks the operator step that asks which assumptions are load-bearing, and
the pitfall of treating load-bearing and cosmetic assumptions alike.

| Theorem | What it says |
|---|---|
| `loadBearing_of_countermodel` | A derivation plus one countermodel for the reduced plan proves `a` load-bearing. |
| `countermodel_falsifies_assumption` | In any such countermodel `a` is false. This matches how the operator explains load-bearing: a wrong assumption sinks the plan. |
| `surface_iff` | `a :: Γ` derives `φ` exactly when `Γ` derives `a → φ`. Making a hidden assumption explicit changes nothing about what the plan proves. |
| `surfacing_is_not_testing` | The surfaced plan `a → b` holds when `a` and `b` are both false. Stating an assumption is no evidence for it. |
| `boolean_test_incomplete` | Limit. In the plan `[a, ¬¬a]`, `a` is load-bearing, because minimal logic cannot get `a` from `¬¬a`. Yet no Boolean countermodel exists, so the countermodel test cannot find it. |

**Not covered.** Whether an assumption is testable, or has been tested. The pitfall of
missing assumptions you are unaware of: in a formal derivation every premise is explicit,
so that pitfall is about modelling, not proof. `surfacing_is_not_testing` is one worked case,
checked by evaluation. It illustrates the point and is not a general theorem.

### IN8 Contrapositive Reasoning (Inversion), with IN6

Definition: "Use logical equivalence that if A then B equals if not B then not A".

| Theorem | What it says |
|---|---|
| `contraposition` (main) | `(p → q) → (¬q → ¬p)` is derivable in minimal logic. |
| `step4_derivable` | `¬(¬q → ¬p) → ¬(p → q)` is derivable. The operator's step 4, a failed contrapositive refutes the implication, holds constructively. |
| `converseContra_not_derivable` | `(¬q → ¬p) → (p → q)` is not derivable. The proof uses a three-valued countermodel, the method of `dne_not_derivable`. |
| `converseContra_bool_valid` | It does hold in every Boolean valuation. |
| `converse_not_valid`, `converse_not_derivable` | The converse `(p → q) → (q → p)`, which a pitfall warns about, is not valid, so it is not derivable either. |
| `frequency_contrapositive_fails` | A pitfall warns against probabilistic claims. Take 90 cases with A and B, 10 with A only, none with B only, and 1 with neither. B holds in 9 of 10 A-cases, but not-A holds in only 1 of 11 not-B cases. |

**Finding.** The "logical equivalence" in the definition is classical. In minimal logic only
one direction holds. The procedure relies only on that direction, so it works as written
even though the definition says more.

**Not covered.** The pitfall that the two forms are logically equivalent while the evidence
for them differs. That is a question about evidence, and this calculus has no notion of it.

**IN6** (Inverse/Proof by Contradiction): "Assume a claim is false, derive logical
impossibility, thus proving the claim true". Concluding a claim from a refuted negation is
double-negation elimination. Main already proves it Boolean-valid and not derivable in
minimal logic. Refuting a claim by deriving falsum from it is constructive, because `¬p` is
defined as `p → ⊥`. One new theorem, `no_contradiction_of_model`, covers the pitfall of
mistaking tension for contradiction: claims that hold together in one valuation cannot
derive falsum.

### CO1 Synergy Principle (Composition)

Definition: "Design combinations where integrated value exceeds sum of parts".

**Reading.** Parts are numbers, a coalition is a list of parts, and value is an
integer-valued function. `Synergy v A B` is the operator's keep-test: `A` and `B` are
disjoint and `v A + v B < v (A ++ B)`.

| Theorem | What it says |
|---|---|
| `integrate_all_best` | Success. If value is superadditive and `v [] = 0`, merging all blocks of a disjoint split is at least as good as keeping them apart. |
| `additive_no_synergy` | Limit. Additive value never passes the keep-test: integration does not always create synergy. |
| `net_has_no_synergy` | Limit. A gross gain of 1 becomes a loss once an integration cost of 2 is counted. |
| `split_beats_merge` | Limit. With coordination overhead, keeping parts apart is strictly better. |
| `pairwise_synergy_not_enough` | Limit. Every pair of three parts passes the keep-test, yet merging all three is worse than a pair plus a single. |

**Finding.** The last result shows why the operator asks about every possible combination,
not only pairs. Superadditivity must hold for combined coalitions too, and synergy between
single parts does not give it. The superadditivity argument is the standard one from
cooperative game theory. No source for it was checked here; the Lean proof is the evidence.

**Gaps.** The pilot does not show that `v [] = 0` is needed, which section 3, point 5 asks for.
It is needed: the constant value −1 is superadditive (−1 + −1 ≤ −1), yet merging no blocks
gives −1, less than the empty sum 0. This was checked in Lean 4.34.1 on 2026-12-24 with no
axioms and is not part of the pilot's 60 theorems. `net_has_no_synergy` and
`split_beats_merge` are single two-part examples, not statements about integration cost or
overhead in general.

### DE1 Root Cause Analysis (5 Whys) (Decomposition)

Definition: "Iteratively ask why problems occur until fundamental cause emerges".

**Reading.** Events are numbers. `causes e` lists the direct causes of `e` in the order they
are asked about, and one "why?" moves to the first. The operator stops after five questions
or at a root, whichever comes first. It then checks that removing the root would have
prevented the problem.

| Theorem | What it says |
|---|---|
| `why_reaches_root`, `why_reaches_root_via_measure` | Success. If every cause has a lower rank than its effect (no cycles), `rank e` whys reach a root. The second theorem gets a root within `rank e` whys from `RecursionExhibit.measure_converges`. `iter_eq_exhibit_iter` proves the file's local `iter` is the same function as `RecursionExhibit.iter`, so both theorems are about the same iteration. |
| `k_whys_not_enough`, `five_whys_stop_early` | Limit. For any budget `k`, some chain is still short of its root after `k` whys. With a cap of five, a six-step chain is cut off. |
| `root_depends_on_question_order` | Limit. With two causes, the root found depends on which is asked about first. The operator warns against assuming a single cause. |
| `overdetermination_defeats_verification` | Limit. If either of two causes alone suffices, removing one does not prevent the problem, so the removal check rejects both. Removing both does prevent it. |
| `loop_never_reaches_root` | Limit. In a feedback loop the chain never reaches a root. |

**Findings.** The cap of five is a trade-off, and the model makes it exact. The operator
treats five as a ceiling to stop over-chaining; the cost is a guaranteed stop short of the
root on deeper chains. The removal check is a but-for test. Halpern (2016) uses
overdetermination to show where it fails: "We certainly wouldn't want to say that there is
no cause, as a naive application of the but-for definition would do." The theorem is a
two-cause instance. Card (2017) criticizes the method; the AHRQ PSNet summary of that paper
says its use "tends to simplify complex problems". The operator's other stopping test, where
the chain changes level, is not modelled. `root_depends_on_question_order` is one example with
two causes. A deepened DE1 should prove it for any event whose causes lead to distinct roots.

### RE1 Recursive Improvement (Kaizen) (Recursion)

Definition: "Continuously refine process through small, frequent enhancements".

**Reading.** A landscape gives each state of a process a list of small changes and a
measured score. One kaizen step takes the first small change that raises the score, and
stays put if none does. The operator rules out redesign and requires measurement; both are
built into the step.

| Theorem | What it says |
|---|---|
| `kaizen_stops`, `kaizen_stops_via_measure` | Success. With scores bounded by `B`, kaizen stops at a local optimum within `B + 1` steps, and within `B − score x` steps by `measure_converges`. As in DE1, `iter_eq_exhibit_iter` ties the local `iter` to `RecursionExhibit.iter`. |
| `ascent_never_stops` | The bound is needed. With unbounded scores, kaizen never stops. |
| `stopped_is_global` | A corollary, not a success theorem. It assumes that every local optimum is global and applies that to the stopped state. |
| `kaizen_stalls_at_local_peak` | Limit. On five states in a line with scores 1, 2, 0, 5, 1, kaizen from the first state stops at score 2, below the peak of 5. |

**Gap.** RE1 has a success theorem for stopping, but none for reaching the best state.
`stopped_is_global` assumes nearly all of its conclusion, so it fails section 3, point 3. A
deepened RE1 should replace the assumption with a condition on the landscape itself, such as
scores that rise to a single peak along a line, and prove from it that local optima are global.

**Finding.** The rule against redesign is what makes the stall possible: the only way off
the lower peak is a change bigger than one step. Papadimitriou and Steiglitz (1977) prove a
strong form for the travelling salesman problem. Judged by their definitions, RE1's related
models (RE2, RE9, RE11, RE13, SY1) include no move out of a local optimum. RE15,
Convergence-Divergence Cycling ("Alternate between expanding possibilities and narrowing to
decisions"), reads like one, and RE13, Gradient Descent Heuristic, shares RE1's limit. Both
links are suggestions, not registry facts.

### SY7 Path Dependence (Systems)

Definition: "Acknowledge how early decisions constrain future options through accumulated
consequences".

**Reading.** The pilot's SY7 file is a deterministic simplification of Arthur (1989), whose
model is stochastic.
Adopters arrive in order, each preferring A or B. Under increasing returns, each adopter joins
the larger installed base, and a tie goes to its own preference. Under constant returns, each
follows its preference.

| Theorem | What it says |
|---|---|
| `lock_in` | Success. Under increasing returns, once A leads, every later adopter chooses A. |
| `path_dependence` | The same three adopters lock into A in one arrival order and into B in another. The first adopter decides. |
| `constant_returns_order_independent` | Contrast. Under constant returns, every reordering gives the same outcome. |
| `locks_into_minority_preference` | One order locks into A although two of the three adopters prefer B. |

**Finding.** The second and third theorems give a test for the operator's warning against
mistaking path-dependent constraints for natural ones: reorder the history and see whether
the outcome moves. "Not necessarily efficient" is Arthur's phrase; here majority preference
stands in for efficiency. These are formal possibilities. They are not evidence that any
real market locked in.

**Gap.** This model locks in on the first adopter: one lead is enough, and every later adopter
follows. In a threshold model, which is how the reviewer reads Arthur's, an adopter's own
preference still counts until one side's lead is large enough to outweigh it.
`path_dependence` and `locks_into_minority_preference` show only the one-adopter case. A
deepened SY7 should give the lead a threshold and prove both that order matters and that
nothing locks in below the threshold.

## 5. Findings for Base120

These came from reading the Base120 text formally. They belong to the Base120 repository,
where registry changes go through its governed version-bump process.

1. IN8's definition calls contraposition a "logical equivalence". That holds only
   classically. The procedure uses only the direction that holds constructively.
2. IN6's last step, from a refuted negation to the claim, is classical. Refutation is
   constructive.
3. CO1's keep-test on pairs of parts does not license merging everything. The step that asks
   about every combination carries weight.
4. DE1's cap of five guarantees a stop short of the root on deeper chains, and its removal
   check rejects every single cause under overdetermination.
5. RE1's ban on redesign is what allows the stall at a local optimum, and its related models
   name no escape move.
6. SY7's operator lists SY7 among its own related models.
7. P1's definition ("Reduce complex problems to foundational truths that cannot be further
   simplified") and its operator steps, which sort assumptions and discard conventions,
   suggest different formal readings. P15 lists P1 as related. A P1 module would have to
   choose one.
8. IN8's second worked example makes the mistake its first pitfall warns about. The claim is
   "if we add tests, bugs decrease". The example tests it with "bugs decreased without tests"
   and says the contrapositive fails. That observation refutes the converse, "if bugs decrease,
   we added tests". The contrapositive, "if bugs do not decrease, we did not add tests", is
   untouched by it. (Found by agy in review; checked against the blob in section 4.)

## 6. What this note does not claim

- **No novelty.** One search found no earlier formalization of a catalogue of thinking
  heuristics in a proof assistant. One search cannot show that none exists.
- **No benefit.** Nothing here shows that Base120, or any model in it, improves decisions.
  The theorems are about formal readings that simplify the prose.
- **One reading per model.** Each model could be formalized in other ways. Each reading here
  names the operator step or pitfall it tracks.
- **Simplifications.** SY7 is deterministic where Arthur's model is stochastic. DE1 and RE1
  show their limits on small finite examples. CO1 uses lists, not sets. P15 uses this
  repository's minimal propositional calculus.
- **Not through this repository's gates.** The pilot was built in a scratch project that
  copies five modules from main. It has not been through CI, admission or review.

### Corrections of 2026-12-24

The reviews of PR #113 found these. The Lean in Appendix B and its hashes are unchanged.

- Section 3 left out rules that MISSION.md and the Seed Lab contract already set.
- `stopped_is_global` was called a success theorem. It is a corollary of its own hypothesis.
- SY7 did not say that its lock-in happens after a single adopter.
- CO1 did not show that its hypothesis `v [] = 0` is needed.
- One-case examples in P15, CO1 and DE1 were not marked as such.
- Module paths were given without their common folder.

By the rule in section 3, as corrected, none of the six pilots is ready to land as it stands:
none has been through admission. CO1, RE1 and SY7 also need the changes to their Lean named in
their sections.

## 7. Proposed next steps

1. Review this note: a non-author of a different model lineage. Done on 2026-12-23 (agy) and
   2026-12-24 (devin).
2. Decide on the acceptance rule in section 3. If it is accepted, add it to `docs/protocols/`.
3. Close the gaps named in section 4, then land the pilots, one PR per model. Each PR adds a module under
   `HummblFormalization/Base120/Semantics/`, the CI build and admission entries for it, new
   candidates with `parent_ids` pointing at the stub, and claims-index prose. The stubs and
   their admitted statements stay as they are.
4. Run a full latent-coverage pass: map every module on main to the Base120 models it already
   says something about.
5. Issue #54 ("Seed Lab: prototype a controlled comparison of Base120-guided and generic
   discovery") can use the deepened models once they exist.

## Open questions

1. What other model-level content exists in modules not read for this note?
2. Should deepened modules sit beside the stubs, as proposed, or replace them? Beside keeps
   every admitted statement identity unchanged.
3. Should the binding to private operator text stay hash-only, as here, or should the
   operator steps and pitfalls be published?
4. Against which logic should "classical only" findings be stated? This note uses the minimal
   logic this repository already has. Reverse contraposition also fails intuitionistically.

## Review log

- 2026-12-23, Parallax Quilt run 1 (advisory; run by the author with the fleet runner at
  `hummbl-io/agents` `3bee51e`). Positions: `ci/deepseek-v4-flash` (adjudicator),
  `@cf/meta/llama-3.3-70b-instruct-fp8-fast` (inversion) and
  `@cf/mistralai/mistral-small-3.1-24b-instruct` (architect), on a statements-only review copy
  of this note (SHA-256 `3ccd86e6ef6ab5cad98343a30fd6678042b31a389f175dc0f274e7a56cbfedb3`)
  that fits the runner's 50,000-character limit. Gate verdict: insufficient evidence, because
  no position caught the planted false claim. Defect search: 14 findings. Two were real and
  are fixed: the six-versus-seven model count, and the missing evidence for the stub count.
  The rest were already disclosed, outside the note's scope, or wrong.
- Before reading the reviews, the author found and fixed six more defects: a theorem missing
  from the IN8 table, unlabelled counts in the frequency example, an over-broad statement
  about PRs #82 and #84, an imprecise statement of the matroid result and an inconsistency in
  repeating it, and an unhedged judgement about RE1's related models. No reviewer found any of
  them.
- Run 2, on the revised copy (SHA-256
  `0fae7c709f9846d8ab90e2c38ce817ded210b1184708aa11f4904060dd878ada`), was meant to use three
  DeepInfra routes. The provider refused all three calls. Fallback routes gave
  two positions (`ci/deepseek-v4-flash`, `@cf/mistralai/mistral-small-3.1-24b-instruct`). Both
  caught the planted claim and 6 of 7 claims converged, but with two positions and no defect
  search the verdict was insufficient evidence.
- Run 3, on the same copy with run 1's three positions. All three caught the planted claim and
  3 of 7 claims converged. Gate verdict: reject, on four contested claims. Three of those
  dissents are about the extractor's paraphrase, not the note: for example, a claim that named
  five of the eight criteria "such as" was marked wrong for leaving out the rest. The fourth
  led to the SY7 change below. One of the 15 defect findings was real. DE1 and RE1 each define a local `iter`, and
  the note treated it as the iteration in `RecursionExhibit.measure_converges` without proving
  that they agree. Both files now prove it (`iter_eq_exhibit_iter`), which brings the count to
  60 theorems. Checking that finding turned up two doc comments attached to the wrong theorem;
  both are fixed. The other 14 findings were about proofs cut from the review copy, quotes not
  in the note, limits the note already states, or were wrong (for example, that `propext` and
  `Quot.sound` are not part of Lean).
- In runs 1 and 2 the claim extractor read the opening as saying the stubs are in the Base120
  repository. The opening now says "in this repository". The SY7 reading now names the pilot
  file, because two run-3 positions could not tell what the deterministic model belonged to.
- These last edits were made after run 3 and have not been through a Quilt run.

## Sources

Read for this note on 2026-12-23. Each entry says where its quotes come from.

- Abdulaziz, M., Ammer, T., Meenakshisundaram, S. and Rimpapa, A. (2025). A Formal Analysis
  of Algorithms for Matroids and Greedoids. arXiv:2505.19816. Formalization:
  doi:10.5281/zenodo.15758230. Quote from the paper.
- Arthur, W. B. (1989). Competing Technologies, Increasing Returns, and Lock-In by Historical
  Events. *The Economic Journal* 99(394), 116–131. doi:10.2307/2234208. Quote from the
  abstract on RePEc (<https://ideas.repec.org/a/ecj/econjl/v99y1989i394p116-31.html>).
- Bundy, A. (2002). A Critique of Proof Planning. LNAI 2408, 160–177, Springer.
  doi:10.1007/3-540-45632-5_7. Quote from Edinburgh report EDI-INF-RR-1311
  (<https://www.inf.ed.ac.uk/publications/report/1311.html>).
- Card, A. J. (2017). The problem with '5 whys'. *BMJ Quality & Safety* 26(8), 671–677
  (online 2016). doi:10.1136/bmjqs-2016-005849. Metadata from Crossref; the quote is from the
  AHRQ PSNet summary (<https://psnet.ahrq.gov/issue/problem-5-whys>).
- Edmonds, J. (1971). Matroids and the greedy algorithm. *Mathematical Programming* 1(1),
  127–136. doi:10.1007/BF01584082. Metadata only.
- Gibbons, J. (1996). The Third Homomorphism Theorem. *Journal of Functional Programming*
  6(4), 657–665. doi:10.1017/S0956796800001908. Quote from the Oxford abstract page
  (<https://cs.ox.ac.uk/publications/publication2365-abstract.html>).
- Halpern, J. Y. (2016). *Actual Causality*. MIT Press. ISBN 9780262035026. Quotes from the
  author's online chapters 1–3
  (<https://www.cs.cornell.edu/home/halpern/papers/causalitybook-ch1-3.html>).
- Le Roux, S. (2007). Acyclicity of Preferences, Nash Equilibria, and Subgame Perfect
  Equilibria: a Formal and Constructive Equivalence. arXiv:0705.3316. Quote from the paper.
- Nagashima, Y. (2019). LiFtEr: Language to Encode Induction Heuristics for Isabelle/HOL.
  APLAS 2019. doi:10.1007/978-3-030-34175-6_14. arXiv:1906.08084. Quote from the abstract.
- Nipkow, T. (2009). Social Choice Theory in HOL: Arrow and Gibbard-Satterthwaite. *Journal
  of Automated Reasoning* 43(3), 289–304. doi:10.1007/s10817-009-9147-4. Quote from the
  author's page (<https://www.proof.cit.tum.de/~nipkow/pubs/arrow.html>).
- Papadimitriou, C. H. and Steiglitz, K. (1977). On the Complexity of Local Search for the
  Traveling Salesman Problem. *SIAM Journal on Computing* 6(1), 76–83. doi:10.1137/0206005.
  Quote from the abstract in the Crossref record.
- Vestergaard, R. (2006). A constructive approach to sequential Nash equilibria.
  *Information Processing Letters* 97(2), 46–51. doi:10.1016/j.ipl.2005.09.010. Metadata
  only; described through Le Roux (2007).
- Wolpert, D. H. and Macready, W. G. (1997). No free lunch theorems for optimization. *IEEE
  Transactions on Evolutionary Computation* 1(1), 67–82. doi:10.1109/4235.585893. Quote from
  the abstract on IBM Research's publication page
  (<https://research.ibm.com/publications/no-free-lunch-theorems-for-optimization>).

### Leads not yet checked

Metadata only. Their content was not read, so nothing above relies on them.

- Martignon, L. and Hoffrage, U. (2002). Fast, frugal, and fit: Simple heuristics for paired
  comparison. *Theory and Decision* 52(1), 29–71. doi:10.1023/A:1015516217425.
- Liebowitz, S. J. and Margolis, S. E. (1990). The Fable of the Keys. *Journal of Law and
  Economics* 33(1), 1–25. doi:10.1086/467198. By its title, a challenge to the QWERTY lock-in
  story; it would matter for any empirical SY7 claim.
- Sultana, N. and Thompson, S. (2008). Mechanical verification of refactorings. PEPM 2008,
  51–60. doi:10.1145/1328408.1328417.
- Bauer, A. (2017). Five stages of accepting constructive mathematics. *Bulletin of the AMS*
  54(3), 481–498 (online 2016). doi:10.1090/bull/1556.
- Not fetched: Spivak and Kent's ologs, Walton's argumentation schemes, TRIZ.

## Appendix A. Build record

- Toolchain `leanprover/lean4:v4.34.1`, the pin in this repository's `lean-toolchain`.
  `lean --version`: Lean (version 4.34.1, x86_64-w64-windows-gnu, commit
  5045d0056413266e57c625dcd7c365b10e377c52, Release).
- A scratch Lake project holding copies of five modules from this repository at `40516cc`,
  byte-identical by git blob: `Logic.lean` (`be2327f1`), `Logic/PeirceUnderivable.lean`
  (`6ccfa3a3`), `Logic/MinimalLogic.lean` (`59fb2d01`), `Logic/IntuitionisticTheorems.lean`
  (`95219eff`) and `RecursionExhibit.lean` (`2fc1611f`). The six pilot files sit in `Pilot/`.
- `lakefile.toml`:

  ```toml
  name = "pilot"

  [[lean_lib]]
  name = "HummblFormalization"
  globs = ["HummblFormalization.Logic.*", "HummblFormalization.RecursionExhibit"]

  [[lean_lib]]
  name = "Pilot"
  globs = ["Pilot.+"]
  ```

- To reproduce: put the five modules (under `HummblFormalization/`) and the six files of
  Appendix B (under `Pilot/`) next to this `lakefile.toml` and the repository's
  `lean-toolchain`, run `lake build HummblFormalization Pilot`, then run `lake env lean`
  on a file of `#print axioms Pilot.<Model>.<theorem>` lines.
- `lake build HummblFormalization Pilot`: exit 0, no errors, no warnings.
- Forbidden tokens (`sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, `partial`,
  `unsafe`) as whole words: none in the six files.
- `#print axioms` for all 60 theorems: 34 with `propext`; 15 with no axioms; 11 with `propext, Quot.sound`.
  None uses `Classical.choice`.

| File | SHA-256 | Theorems | Axioms by theorem |
|---|---|---|---|
| `Pilot/P15.lean` | `16034e0033b98ebe945f31e78cdc5909be094db5197ad9ea6173b7f75e845c8a` | 9 | propext: `not_derivable_of_countermodel`, `loadBearing_of_countermodel`, `satisfies_of_without`, `countermodel_falsifies_assumption`, `weakening`, `surface_iff`, `example_loadBearing`, `boolean_test_incomplete`; none: `surfacing_is_not_testing` |
| `Pilot/IN8.lean` | `cca91f8aa37341d40dd09f59f2f7aead74985a2f6654fc309d708df2c63b09e3` | 8 | propext: `step4_derivable`, `converseContra_not_derivable`, `converseContra_bool_valid`, `converse_not_derivable`, `in6_proof_of_negation`, `no_contradiction_of_model`; none: `converse_not_valid`, `frequency_contrapositive_fails` |
| `Pilot/CO1.lean` | `52fdc407cc77152544adf4f7633dc81c26ca0e7f4fc4ffb95411e1bb6d6b4a1d` | 9 | propext: `additive_append`, `additive_no_synergy`, `mem_merge`, `integrate_all_best`, `disjoint_singletons`, `gross_has_synergy`, `pairwise_synergy_not_enough`; none: `net_has_no_synergy`, `split_beats_merge` |
| `Pilot/DE1.lean` | `9f7d796cf4fce8c99b00a2610402746814f89a0b10114033e8cbf51c5afad086` | 13 | propext: `iter_fixed`, `why_decreasing`, `root_of_fixed`, `why_reaches_root_via_measure`, `chain_iter`, `k_whys_not_enough`, `five_whys_stop_early`; none: `exhibit_iter_shift`, `iter_eq_exhibit_iter`, `root_depends_on_question_order`, `overdetermination_defeats_verification`, `loop_never_reaches_root`; propext, Quot.sound: `why_reaches_root` |
| `Pilot/RE1.lean` | `5fa7ad03ccb3a7aee9b849373c5abb148d3fd176234e75f40b66904bbec21441` | 12 | propext: `iter_fixed`, `improve_monotone`, `kaizen_stalls_at_local_peak`; none: `exhibit_iter_shift`, `iter_eq_exhibit_iter`; propext, Quot.sound: `localOpt_of_fixed`, `progress`, `kaizen_stops`, `improve_decreasing`, `kaizen_stops_via_measure`, `ascent_never_stops`, `stopped_is_global` |
| `Pilot/SY7.lean` | `2ca11b998373e5b79c01e237482a85ab457f57a12b99bc2cde831b1e77195650` | 9 | propext: `step_false_true`, `step_false_false`, `prefCount_perm`; propext, Quot.sound: `constant_returns_counts`, `constant_returns_order_independent`, `lock_in`; none: `path_dependence`, `constant_returns_same`, `locks_into_minority_preference` |

## Appendix B. Lean source

Scratch files, not built by this repository's CI. The SHA-256 of each file is in Appendix A.

<details>
<summary><code>Pilot/P15.lean</code></summary>

```lean
import HummblFormalization.Logic
import HummblFormalization.Logic.MinimalLogic

/-!
# Pilot P15: Assumption Surfacing (scratch feasibility check, not repo code)

Public definition (Base120 registry v1.0.0): "Explicitly identify and document beliefs
underlying plans or models".

Reading: a plan is a premise list `Γ` with a conclusion `φ`. An assumption is
load-bearing when the conclusion is derivable with it and not without it. The operator
asks which assumptions are load-bearing (step 4) and warns against failing to separate
load-bearing from cosmetic ones (pitfall 2).
-/

namespace Pilot.P15

open HummblFormalization.Logic

/-- The plan with every copy of `a` removed. -/
def without (Γ : List Formula) (a : Formula) : List Formula :=
  Γ.filter (fun ψ => decide (ψ ≠ a))

/-- `a` is load-bearing for `φ` in plan `Γ`. -/
def LoadBearing (Γ : List Formula) (a φ : Formula) : Prop :=
  Derivation Γ φ ∧ ¬ Derivation (without Γ a) φ

/-- A countermodel blocks derivability (soundness, read backwards). -/
theorem not_derivable_of_countermodel {Δ : List Formula} {φ : Formula} {v : Valuation}
    (hv : Satisfies v Δ) (hφ : eval v φ = false) : ¬ Derivation Δ φ := by
  intro h
  have := derivation_sound h v hv
  rw [hφ] at this
  exact absurd this (by decide)

/-- Detection: a derivation plus one countermodel for the plan without `a` certifies
that `a` is load-bearing. -/
theorem loadBearing_of_countermodel {Γ : List Formula} {a φ : Formula} {v : Valuation}
    (hd : Derivation Γ φ) (hv : Satisfies v (without Γ a)) (hφ : eval v φ = false) :
    LoadBearing Γ a φ :=
  ⟨hd, not_derivable_of_countermodel hv hφ⟩

theorem satisfies_of_without {Γ : List Formula} {a : Formula} {v : Valuation}
    (hv : Satisfies v (without Γ a)) (ha : eval v a = true) : Satisfies v Γ := by
  intro ψ hψ
  by_cases h : ψ = a
  · subst h; exact ha
  · exact hv ψ (List.mem_filter.mpr ⟨hψ, decide_eq_true h⟩)

/-- Reading of step 4 (a wrong load-bearing assumption sinks the plan): in every
countermodel that certifies `a`, `a` itself is false. The witness is a world where the
assumption fails and the conclusion fails with it. -/
theorem countermodel_falsifies_assumption {Γ : List Formula} {a φ : Formula}
    {v : Valuation} (hd : Derivation Γ φ) (hv : Satisfies v (without Γ a))
    (hφ : eval v φ = false) : eval v a = false := by
  cases ha : eval v a with
  | false => rfl
  | true =>
    have := derivation_sound hd v (satisfies_of_without hv ha)
    rw [hφ] at this
    exact absurd this (by decide)

/-- Weakening: adding beliefs never removes conclusions. -/
theorem weakening {Γ : List Formula} {φ : Formula} (h : Derivation Γ φ) :
    ∀ {Δ : List Formula}, (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → Derivation Δ φ := by
  induction h with
  | assumption hmem => intro Δ hsub; exact .assumption (hsub _ hmem)
  | truth => intro Δ _; exact .truth
  | andIntro _ _ ih₁ ih₂ => intro Δ hsub; exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andLeft _ ih => intro Δ hsub; exact .andLeft (ih hsub)
  | andRight _ ih => intro Δ hsub; exact .andRight (ih hsub)
  | impIntro _ ih =>
      intro Δ hsub
      exact .impIntro (ih (fun ψ hψ => by
        rw [List.mem_cons] at hψ ⊢
        exact hψ.imp id (hsub ψ)))
  | modusPonens _ _ ih₁ ih₂ => intro Δ hsub; exact .modusPonens (ih₁ hsub) (ih₂ hsub)

/-- Surfacing is lossless (the deduction theorem): a hidden belief and an explicit
antecedent prove the same things. -/
theorem surface_iff {Γ : List Formula} {a φ : Formula} :
    Derivation (a :: Γ) φ ↔ Derivation Γ (.imp a φ) := by
  constructor
  · exact .impIntro
  · intro h
    exact .modusPonens (weakening h (fun ψ hψ => by simp [hψ])) (.assumption (by simp))

/-- Limit: surfacing is not testing. The surfaced plan `a → b` holds in a valuation
where `a` and `b` are both false, so stating an assumption is no evidence for it
(the operator keeps testing as a separate step). -/
theorem surfacing_is_not_testing :
    ∃ v : Valuation, eval v (.imp (.atom 0) (.atom 1)) = true ∧
      eval v (.atom 0) = false ∧ eval v (.atom 1) = false :=
  ⟨fun _ => false, by decide⟩

/-- Worked example: plan `[a, a → b]` with conclusion `b`; `a` is load-bearing. -/
theorem example_loadBearing :
    LoadBearing [.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0) (.atom 1) := by
  have hw : without [Formula.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0)
      = [.imp (.atom 0) (.atom 1)] := by decide
  apply loadBearing_of_countermodel (v := fun _ => false)
  · exact .modusPonens (p := .atom 0) (.assumption (by simp)) (.assumption (by simp))
  · rw [hw]
    intro ψ hψ
    rw [List.mem_singleton] at hψ
    subst hψ
    rfl
  · rfl

/-- `¬¬a`, written out. -/
def nn0 : Formula := .imp (.imp (.atom 0) .falsum) .falsum

/-- Limit: the countermodel test is sound but incomplete for this minimal calculus.
`a` is load-bearing in the plan `[a, ¬¬a]`, because minimal logic cannot recover `a`
from `¬¬a`, yet every valuation that satisfies the reduced plan makes `a` true, so no
Boolean countermodel exists. -/
theorem boolean_test_incomplete :
    LoadBearing [.atom 0, nn0] (.atom 0) (.atom 0) ∧
      ∀ v : Valuation, Satisfies v (without [.atom 0, nn0] (.atom 0)) →
        eval v (.atom 0) = true := by
  have hw : without [Formula.atom 0, nn0] (.atom 0) = [nn0] := by decide
  refine ⟨⟨.assumption (by simp), ?_⟩, ?_⟩
  · rw [hw]
    intro h
    exact HummblFormalization.Logic.Minimal.dne_not_derivable (surface_iff.mp h)
  · intro v hv
    rw [hw] at hv
    have := hv nn0 (by simp)
    cases h0 : v 0
    · simp [nn0, eval, h0] at this
    · simp [eval, h0]

end Pilot.P15
```

</details>

<details>
<summary><code>Pilot/IN8.lean</code></summary>

```lean
import HummblFormalization.Logic.MinimalLogic
import HummblFormalization.Logic.IntuitionisticTheorems

/-!
# Pilot IN8: Contrapositive Reasoning, with an IN6 binding
(scratch feasibility check, not repo code)

Public definition (Base120 registry v1.0.0): "Use logical equivalence that if A then B
equals if not B then not A".

Result shape: the direction the operator's procedure uses (step 4: a failed
contrapositive refutes the implication) holds in minimal logic. The "equivalence" in the
definition needs classical (Boolean) semantics. The converse, which pitfall 1 warns
against, is not valid at all.
-/

namespace Pilot.IN8

open HummblFormalization.Logic
open HummblFormalization.Logic.Theorems (neg hyp contraposition)
open HummblFormalization.Logic.Peirce (G3)
open HummblFormalization.Logic.Minimal (evalF evalF_sound_strong)

/-- Step 4: `¬(¬q → ¬p) → ¬(p → q)` is derivable in minimal logic. -/
theorem step4_derivable (p q : Formula) :
    Derivation [] (.imp (neg (.imp (neg q) (neg p))) (neg (.imp p q))) :=
  .impIntro (.impIntro
    (.modusPonens (hyp (φ := neg (.imp (neg q) (neg p))) (by simp))
      (.impIntro (.impIntro
        (.modusPonens (hyp (φ := neg q) (by simp))
          (.modusPonens (hyp (φ := .imp p q) (by simp)) (hyp (φ := p) (by simp))))))))

/-- Back from the contrapositive: `(¬q → ¬p) → (p → q)`, with `p = atom 1`, `q = atom 0`. -/
def converseContra : Formula :=
  .imp (.imp (neg (.atom 0)) (neg (.atom 1))) (.imp (.atom 1) (.atom 0))

/-- The half of the "equivalence" that goes back from the contrapositive is not
derivable in minimal logic (G3 countermodel: `falsum ↦ one`, `atom 1 ↦ one`,
`atom 0 ↦ half`). -/
theorem converseContra_not_derivable : ¬ Derivation [] converseContra := by
  intro hderiv
  let f : G3 := .one
  let v : Nat → G3 := fun n => if n = 1 then .one else .half
  have hb : ∀ ψ ∈ ([] : List Formula), G3.one ≤ evalF f v ψ := by
    intro ψ h; cases h
  have h1 := evalF_sound_strong hderiv f v G3.one hb
  have h2 : evalF f v converseContra = G3.half := by
    simp [converseContra, neg, evalF, v, f]
    decide
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- ... but it is Boolean-valid: classically the two forms are equivalent. -/
theorem converseContra_bool_valid (v : Valuation) : eval v converseContra = true := by
  cases h0 : v 0 <;> cases h1 : v 1 <;> simp [converseContra, neg, eval, h0, h1]

/-- Pitfall 1 (contrapositive versus converse): `(p → q) → (q → p)` is not valid. -/
def converse : Formula := .imp (.imp (.atom 1) (.atom 0)) (.imp (.atom 0) (.atom 1))

theorem converse_not_valid : ∃ v : Valuation, eval v converse = false :=
  ⟨fun n => if n = 0 then true else false, by decide⟩

theorem converse_not_derivable : ¬ Derivation [] converse := by
  intro h
  obtain ⟨v, hv⟩ := converse_not_valid
  have := derivation_sound h v (by intro φ hφ; cases hφ)
  rw [hv] at this
  exact absurd this (by decide)

/-- Pitfall 3 (probabilistic claims). `table a b` counts cases with `A = a`, `B = b`. -/
def table : Bool → Bool → Nat
  | true, true => 90
  | true, false => 10
  | false, true => 0
  | false, false => 1

/-- B holds in at least 9/10 of the A-cases, yet not-A holds in under 1/10 of the
not-B cases: "if A then usually B" does not give "if not B then usually not A". -/
theorem frequency_contrapositive_fails :
    9 * (table true true + table true false) ≤ 10 * table true true ∧
      10 * table false false < table true false + table false false := by
  decide

/-! ## IN6 binding (Inverse / Proof by Contradiction)

Public definition: "Assume a claim is false, derive logical impossibility, thus proving
the claim true". Concluding the claim from a refuted negation is double-negation
elimination, which main already shows is Boolean-valid
(`Minimal.dne_bool_valid`) but not derivable in minimal logic
(`Minimal.dne_not_derivable`). Refuting a claim by deriving falsum from it is
constructive: `¬p` is by definition `p → ⊥`. -/

theorem in6_proof_of_negation (p : Formula) : Derivation [] (.imp (neg p) (neg p)) :=
  identity (neg p)

/-- IN6 pitfall 3 (tension is not contradiction): claims that hold together in one
valuation cannot derive falsum. -/
theorem no_contradiction_of_model {Γ : List Formula} {v : Valuation}
    (hv : Satisfies v Γ) : ¬ Derivation Γ .falsum := by
  intro h
  have := derivation_sound h v hv
  exact absurd this (by simp [eval])

example := @HummblFormalization.Logic.Minimal.dne_not_derivable
example := @HummblFormalization.Logic.Minimal.dne_bool_valid
example := @contraposition

end Pilot.IN8
```

</details>

<details>
<summary><code>Pilot/CO1.lean</code></summary>

```lean
/-!
# Pilot CO1: Synergy Principle (scratch feasibility check, not repo code)

Public definition (Base120 registry v1.0.0): "Design combinations where integrated value
exceeds sum of parts".

Reading: the operator keeps a combination when its value beats the standalone sum
(step 4) and drops it when integration cost eats the gain (step 5); it warns that
integration often adds overhead (pitfall 1) and that cost is often left out (pitfall 2).

Carrier: parts are `Nat` indices, a coalition is a list of parts, value is `Int`.
Success: superadditive value makes full integration at least as good as any split.
Limits: additive value never has synergy; integration cost can erase gross synergy;
overhead can make splitting strictly better; and synergy for every pair of parts does
not license merging all of them.
-/

namespace Pilot.CO1

abbrev Coalition := List Nat

def Disjoint (A B : Coalition) : Prop := ∀ x, x ∈ A → x ∉ B

def Superadditive (v : Coalition → Int) : Prop :=
  ∀ A B, Disjoint A B → v A + v B ≤ v (A ++ B)

/-- The operator's keep-test. -/
def Synergy (v : Coalition → Int) (A B : Coalition) : Prop :=
  Disjoint A B ∧ v A + v B < v (A ++ B)

/-- Additive value: each part contributes a fixed amount whatever it is combined with. -/
def additive (w : Nat → Int) : Coalition → Int
  | [] => 0
  | x :: xs => w x + additive w xs

theorem additive_append (w : Nat → Int) (A B : Coalition) :
    additive w (A ++ B) = additive w A + additive w B := by
  induction A with
  | nil => simp [additive]
  | cons x xs ih => simp [additive, ih, Int.add_assoc]

/-- Limit (pitfall 1): under additive value no combination has synergy. -/
theorem additive_no_synergy (w : Nat → Int) (A B : Coalition) :
    ¬ Synergy (additive w) A B := by
  intro ⟨_, h⟩
  rw [additive_append] at h
  exact Int.lt_irrefl _ h

def merge : List Coalition → Coalition
  | [] => []
  | b :: bs => b ++ merge bs

def blocksValue (v : Coalition → Int) : List Coalition → Int
  | [] => 0
  | b :: bs => v b + blocksValue v bs

def PairwiseDisjoint : List Coalition → Prop
  | [] => True
  | b :: bs => (∀ c, c ∈ bs → Disjoint b c) ∧ PairwiseDisjoint bs

theorem mem_merge {x : Nat} : ∀ {bs : List Coalition}, x ∈ merge bs → ∃ c, c ∈ bs ∧ x ∈ c
  | [], h => by simp [merge] at h
  | b :: bs, h => by
      simp only [merge, List.mem_append] at h
      rcases h with h | h
      · exact ⟨b, by simp, h⟩
      · obtain ⟨c, hc, hx⟩ := mem_merge h
        exact ⟨c, by simp [hc], hx⟩

/-- Success: with superadditive value, integrating every block is at least as good as
keeping the blocks apart. -/
theorem integrate_all_best (v : Coalition → Int) (hv : Superadditive v) (h0 : v [] = 0) :
    ∀ bs, PairwiseDisjoint bs → blocksValue v bs ≤ v (merge bs)
  | [], _ => by simp [blocksValue, merge, h0]
  | b :: bs, h => by
      have ⟨hb, hbs⟩ : (∀ c, c ∈ bs → Disjoint b c) ∧ PairwiseDisjoint bs := h
      have ih := integrate_all_best v hv h0 bs hbs
      have hd : Disjoint b (merge bs) := by
        intro x hx hxm
        obtain ⟨c, hc, hxc⟩ := mem_merge hxm
        exact hb c hc x hx hxc
      have h1 : v b + blocksValue v bs ≤ v b + v (merge bs) := Int.add_le_add_left ih _
      have h2 := hv b (merge bs) hd
      simp only [blocksValue, merge]
      exact Int.le_trans h1 h2

theorem disjoint_singletons {a b : Nat} (h : a ≠ b) : Disjoint [a] [b] := by
  intro x hx hxb
  rw [List.mem_singleton] at hx hxb
  subst hx
  exact h hxb

/-- Gross value: one part is worth 1, two or more together are worth 3. -/
def gross (S : Coalition) : Int := if S.length ≥ 2 then 3 else S.length

/-- Net value after an integration cost of 2 for any combined unit. -/
def net (S : Coalition) : Int := gross S - (if S.length ≥ 2 then 2 else 0)

theorem gross_has_synergy : Synergy gross [0] [1] :=
  ⟨disjoint_singletons (by decide), by decide⟩

/-- Limit (pitfall 2): counting the integration cost removes the synergy. -/
theorem net_has_no_synergy : ¬ Synergy net [0] [1] := by
  intro ⟨_, h⟩
  exact absurd h (by decide)

/-- Coordination overhead: together worth less than apart. -/
def overhead (S : Coalition) : Int := if S.length ≥ 2 then 1 else S.length

/-- Limit (pitfall 1): without superadditivity, keeping parts separate can be strictly
better. -/
theorem split_beats_merge :
    overhead (merge [[0], [1]]) < blocksValue overhead [[0], [1]] := by
  decide

/-- Limit (why step 2 asks about each possible combination): every pair of single parts
passes the keep-test, yet merging all three is worse than a pair plus a single. -/
theorem pairwise_synergy_not_enough :
    Synergy gross [0] [1] ∧ Synergy gross [0] [2] ∧ Synergy gross [1] [2] ∧
      gross (merge [[0, 1], [2]]) < blocksValue gross [[0, 1], [2]] :=
  ⟨⟨disjoint_singletons (by decide), by decide⟩,
   ⟨disjoint_singletons (by decide), by decide⟩,
   ⟨disjoint_singletons (by decide), by decide⟩,
   by decide⟩

end Pilot.CO1
```

</details>

<details>
<summary><code>Pilot/DE1.lean</code></summary>

```lean
import HummblFormalization.RecursionExhibit

/-!
# Pilot DE1: Root Cause Analysis (5 Whys) (scratch feasibility check, not repo code)

Public definition (Base120 registry v1.0.0): "Iteratively ask why problems occur until
fundamental cause emerges".

Reading: the operator asks "why?" repeatedly, stopping after at most five questions or
at a root, whichever comes first (step 4), and then checks that removing the root would
have prevented the problem (step 6). Its pitfalls include the single-cause assumption
(pitfall 3). Step 5's stopping test (the chain changes level) is not modelled.

Carrier: events are `Nat`; `causes e` lists direct causes in the order they are asked
about. Success: in an acyclic cause graph, `rank e` whys reach a root. Limits: any fixed
budget stops some chains early; the root found depends on which cause is followed; the
removal check rejects every single cause under overdetermination; a feedback loop has no
root at all.
-/

namespace Pilot.DE1

open HummblFormalization.RecursionExhibit (StrictlyDecreasingOnNonFixed measure_converges)

abbrev CauseMap := Nat → List Nat

def IsRoot (causes : CauseMap) (e : Nat) : Prop := causes e = []

instance (causes : CauseMap) (e : Nat) : Decidable (IsRoot causes e) :=
  inferInstanceAs (Decidable (causes e = []))

/-- One "why?": move to the first listed cause; a root stays put. -/
def why (causes : CauseMap) (e : Nat) : Nat :=
  match causes e with
  | [] => e
  | c :: _ => c

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_fixed {f : Nat → Nat} {x : Nat} (hx : f x = x) : ∀ n, iter f n x = x
  | 0 => rfl
  | n + 1 => by simp [iter, hx, iter_fixed hx n]

/-- `RecursionExhibit.iter` applies `f` last; moving one step to the front changes nothing. -/
theorem exhibit_iter_shift (f : Nat → Nat) : ∀ n x,
    HummblFormalization.RecursionExhibit.iter f n (f x) =
      f (HummblFormalization.RecursionExhibit.iter f n x)
  | 0, _ => rfl
  | n + 1, x => by
    show f (HummblFormalization.RecursionExhibit.iter f n (f x)) =
      f (f (HummblFormalization.RecursionExhibit.iter f n x))
    rw [exhibit_iter_shift f n x]

/-- The local `iter` applies `f` first, which keeps the inductions below short. It is the
same function as `RecursionExhibit.iter`. -/
theorem iter_eq_exhibit_iter (f : Nat → Nat) : ∀ n x,
    iter f n x = HummblFormalization.RecursionExhibit.iter f n x
  | 0, _ => rfl
  | n + 1, x => by
    show iter f n (f x) = f (HummblFormalization.RecursionExhibit.iter f n x)
    rw [iter_eq_exhibit_iter f n (f x), exhibit_iter_shift f n x]

/-- Acyclic cause graph: every direct cause has strictly smaller rank. -/
def Ranked (causes : CauseMap) (rank : Nat → Nat) : Prop :=
  ∀ e c, c ∈ causes e → rank c < rank e

/-- Success: `n ≥ rank e` whys from `e` end at a root. -/
theorem why_reaches_root (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank) :
    ∀ n e, rank e ≤ n → IsRoot causes (iter (why causes) n e) := by
  intro n
  induction n with
  | zero =>
    intro e hr
    have hroot : causes e = [] := by
      cases hc : causes e with
      | nil => rfl
      | cons c cs =>
        have := h e c (by simp [hc])
        omega
    simpa [IsRoot, iter] using hroot
  | succ n ih =>
    intro e hr
    show IsRoot causes (iter (why causes) n (why causes e))
    cases hc : causes e with
    | nil =>
      have hw : why causes e = e := by simp [why, hc]
      rw [hw, iter_fixed hw n]
      exact hc
    | cons c cs =>
      have hw : why causes e = c := by simp [why, hc]
      have hlt := h e c (by simp [hc])
      rw [hw]
      exact ih c (by omega)

/-- A why that moves strictly lowers the rank. -/
theorem why_decreasing (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank) :
    StrictlyDecreasingOnNonFixed (why causes) rank := by
  intro e hmove
  cases hc : causes e with
  | nil =>
    have : why causes e = e := by simp [why, hc]
    exact absurd this hmove
  | cons c cs =>
    have hw : why causes e = c := by simp [why, hc]
    rw [hw]
    exact h e c (by simp [hc])

theorem root_of_fixed (causes : CauseMap) (rank : Nat → Nat) (h : Ranked causes rank)
    (e : Nat) (hfix : why causes e = e) : IsRoot causes e := by
  cases hc : causes e with
  | nil => exact hc
  | cons c cs =>
    have hw : why causes e = c := by simp [why, hc]
    have hlt := h e c (by simp [hc])
    rw [hw] at hfix
    rw [hfix] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

/-- Success through the repository's general termination theorem
`RecursionExhibit.measure_converges`, with `rank` as the measure: some `k ≤ rank e` whys
reach a root. By `iter_eq_exhibit_iter`, this is the iteration of `why_reaches_root`. -/
theorem why_reaches_root_via_measure (causes : CauseMap) (rank : Nat → Nat)
    (h : Ranked causes rank) (e : Nat) :
    ∃ k, k ≤ rank e ∧
      IsRoot causes (HummblFormalization.RecursionExhibit.iter (why causes) k e) := by
  obtain ⟨k, hk, hfix⟩ := measure_converges (why causes) rank (why_decreasing causes rank h) e
  exact ⟨k, hk, root_of_fixed causes rank h _ hfix⟩

/-- A linear chain: each event's only cause is its predecessor; `0` is the root. -/
def chain : CauseMap := fun n => if n = 0 then [] else [n - 1]

theorem chain_iter (k : Nat) : iter (why chain) k (k + 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show iter (why chain) k (why chain (k + 2)) = 1
    have : why chain (k + 2) = k + 1 := by simp [why, chain]
    rw [this, ih]

/-- Limit (the cap in step 4): for every budget `k`, event `k + 1` is still not at a root
after `k` whys. -/
theorem k_whys_not_enough (k : Nat) : ¬ IsRoot chain (iter (why chain) k (k + 1)) := by
  rw [chain_iter]; decide

theorem five_whys_stop_early : ¬ IsRoot chain (iter (why chain) 5 6) := k_whys_not_enough 5

/-- Event 2 has two direct causes, 0 and 1, both roots. -/
def fork : CauseMap := fun n => if n = 2 then [0, 1] else []

/-- An analyst who follows the last-listed cause. -/
def whyLast (causes : CauseMap) (e : Nat) : Nat :=
  match (causes e).reverse with
  | [] => e
  | c :: _ => c

/-- Limit (pitfall 3): with two causes, the root found depends on which question is
asked first. -/
theorem root_depends_on_question_order :
    IsRoot fork (why fork 2) ∧ IsRoot fork (whyLast fork 2) ∧
      why fork 2 ≠ whyLast fork 2 := by
  decide

/-- Structural equation: the problem occurs if either sufficient cause occurs. -/
def problem (a b : Bool) : Bool := a || b

/-- Step 6 as a but-for test: removing the cause prevents the problem. -/
def preventsA (a b : Bool) : Bool := problem a b && !problem false b
def preventsB (a b : Bool) : Bool := problem a b && !problem a false

/-- Limit (step 6 under overdetermination): each cause alone suffices, yet removing
either one alone does not prevent the problem, so the check rejects both. Removing
both does prevent it: the cause is the pair. -/
theorem overdetermination_defeats_verification :
    problem true false = true ∧ problem false true = true ∧
      preventsA true true = false ∧ preventsB true true = false ∧
      problem false false = false := by
  decide

/-- A feedback loop: 0 is caused by 1 and 1 by 0. -/
def loop : CauseMap := fun n => if n = 0 then [1] else if n = 1 then [0] else []

/-- Limit: in a feedback loop the why-chain never reaches a root. -/
theorem loop_never_reaches_root : ∀ k, ¬ IsRoot loop (iter (why loop) k 0) := by
  have hinv : ∀ k x, (x = 0 ∨ x = 1) →
      (iter (why loop) k x = 0 ∨ iter (why loop) k x = 1) := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      show iter (why loop) k (why loop x) = 0 ∨ iter (why loop) k (why loop x) = 1
      apply ih
      rcases hx with rfl | rfl <;> decide
  intro k hroot
  rcases hinv k 0 (Or.inl rfl) with h | h <;> rw [h] at hroot <;>
    exact absurd hroot (by decide)

end Pilot.DE1
```

</details>

<details>
<summary><code>Pilot/RE1.lean</code></summary>

```lean
import HummblFormalization.RecursionExhibit

/-!
# Pilot RE1: Recursive Improvement (Kaizen) (scratch feasibility check, not repo code)

Public definition (Base120 registry v1.0.0): "Continuously refine process through
small, frequent enhancements".

Reading: the operator makes one small improvement at a time, never a redesign
(step 2, pitfall 1), measures it (step 4) and repeats (step 5).

Carrier: process states `Nat`, small changes `nbrs x`, measured score `score x`.
Success: with a bounded score, kaizen stops, and where it stops is a local optimum;
where every local optimum is global, that is a global optimum. Limit: on a two-peak
landscape kaizen stalls at the lower peak. The ban on redesign is what makes the stall
possible.
-/

namespace Pilot.RE1

open HummblFormalization.RecursionExhibit (StrictlyDecreasingOnNonFixed measure_converges)

structure Landscape where
  nbrs : Nat → List Nat
  score : Nat → Nat

/-- One kaizen step: take the first small change that measurably improves the score. -/
def improve (L : Landscape) (x : Nat) : Nat :=
  match (L.nbrs x).find? (fun y => decide (L.score x < L.score y)) with
  | some y => y
  | none => x

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_fixed {f : Nat → Nat} {x : Nat} (hx : f x = x) : ∀ n, iter f n x = x
  | 0 => rfl
  | n + 1 => by simp [iter, hx, iter_fixed hx n]

/-- `RecursionExhibit.iter` applies `f` last; moving one step to the front changes nothing. -/
theorem exhibit_iter_shift (f : Nat → Nat) : ∀ n x,
    HummblFormalization.RecursionExhibit.iter f n (f x) =
      f (HummblFormalization.RecursionExhibit.iter f n x)
  | 0, _ => rfl
  | n + 1, x => by
    show f (HummblFormalization.RecursionExhibit.iter f n (f x)) =
      f (f (HummblFormalization.RecursionExhibit.iter f n x))
    rw [exhibit_iter_shift f n x]

/-- The local `iter` applies `f` first, which keeps the inductions below short. It is the
same function as `RecursionExhibit.iter`. -/
theorem iter_eq_exhibit_iter (f : Nat → Nat) : ∀ n x,
    iter f n x = HummblFormalization.RecursionExhibit.iter f n x
  | 0, _ => rfl
  | n + 1, x => by
    show iter f n (f x) = f (HummblFormalization.RecursionExhibit.iter f n x)
    rw [iter_eq_exhibit_iter f n (f x), exhibit_iter_shift f n x]

def LocalOpt (L : Landscape) (x : Nat) : Prop :=
  ∀ y, y ∈ L.nbrs x → L.score y ≤ L.score x

/-- Each step stays put or strictly raises the score. -/
theorem improve_monotone (L : Landscape) (x : Nat) :
    improve L x = x ∨ L.score x < L.score (improve L x) := by
  unfold improve
  split
  · next y hy =>
    right
    have := List.find?_some hy
    simpa using this
  · left; rfl

/-- Where kaizen stops is a local optimum. -/
theorem localOpt_of_fixed (L : Landscape) (x : Nat) (h : improve L x = x) :
    LocalOpt L x := by
  intro y hy
  unfold improve at h
  split at h
  · next z hz =>
    have := List.find?_some hz
    simp only [decide_eq_true_eq] at this
    rw [h] at this
    exact absurd this (Nat.lt_irrefl _)
  · next hnone =>
    have := List.find?_eq_none.mp hnone y hy
    simp only [decide_eq_true_eq] at this
    omega

theorem progress (L : Landscape) : ∀ n x,
    improve L (iter (improve L) n x) = iter (improve L) n x ∨
      L.score x + n ≤ L.score (iter (improve L) n x) := by
  intro n
  induction n with
  | zero => intro x; right; simp [iter]
  | succ n ih =>
    intro x
    show improve L (iter (improve L) n (improve L x)) = iter (improve L) n (improve L x) ∨
      L.score x + (n + 1) ≤ L.score (iter (improve L) n (improve L x))
    rcases improve_monotone L x with hfix | hlt
    · left
      rw [hfix, iter_fixed hfix n, hfix]
    · rcases ih (improve L x) with h | h
      · left; exact h
      · right; omega

/-- Termination: with scores bounded by `B`, kaizen stops within `B + 1` steps. -/
theorem kaizen_stops (L : Landscape) (B : Nat) (hB : ∀ x, L.score x ≤ B) (x : Nat) :
    improve L (iter (improve L) (B + 1) x) = iter (improve L) (B + 1) x := by
  rcases progress L (B + 1) x with h | h
  · exact h
  · have := hB (iter (improve L) (B + 1) x)
    omega

/-- A step that moves strictly lowers `B - score`. -/
theorem improve_decreasing (L : Landscape) (B : Nat) (hB : ∀ x, L.score x ≤ B) :
    StrictlyDecreasingOnNonFixed (improve L) (fun x => B - L.score x) := by
  intro x hmove
  rcases improve_monotone L x with h | h
  · exact absurd h hmove
  · have := hB (improve L x)
    show B - L.score (improve L x) < B - L.score x
    omega

/-- Termination through `RecursionExhibit.measure_converges`, with measure `B - score`: a
local optimum within `B - score x` steps, a sharper bound than `kaizen_stops`. By
`iter_eq_exhibit_iter`, this is the iteration of `kaizen_stops`. -/
theorem kaizen_stops_via_measure (L : Landscape) (B : Nat) (hB : ∀ x, L.score x ≤ B)
    (x : Nat) : ∃ k, k ≤ B - L.score x ∧
      LocalOpt L (HummblFormalization.RecursionExhibit.iter (improve L) k x) := by
  obtain ⟨k, hk, hfix⟩ :=
    measure_converges (improve L) (fun x => B - L.score x) (improve_decreasing L B hB) x
  exact ⟨k, hk, localOpt_of_fixed L _ hfix⟩

/-- An unbounded landscape: every state has a better neighbour. -/
def ascent : Landscape where
  nbrs := fun x => [x + 1]
  score := fun x => x

/-- The bound in `kaizen_stops` is needed: without it, kaizen never stops. -/
theorem ascent_never_stops (x : Nat) : improve ascent x ≠ x := by
  intro h
  have := localOpt_of_fixed ascent x h (x + 1) (List.mem_singleton.mpr rfl)
  exact absurd this (by show ¬ (x + 1 ≤ x); omega)

/-- Every local optimum in `S` is a global optimum on `S`. -/
def LocalIsGlobal (L : Landscape) (S : List Nat) : Prop :=
  ∀ x, x ∈ S → LocalOpt L x → ∀ y, y ∈ S → L.score y ≤ L.score x

/-- Success: where every local optimum is global, a stopped kaizen run is at a global
optimum. -/
theorem stopped_is_global (L : Landscape) (S : List Nat) (hE : LocalIsGlobal L S)
    (x : Nat) (hx : x ∈ S) (hstop : improve L x = x) :
    ∀ y, y ∈ S → L.score y ≤ L.score x :=
  hE x hx (localOpt_of_fixed L x hstop)

/-- Five states on a line with scores 1, 2, 0, 5, 1. -/
def twoPeaks : Landscape where
  nbrs := fun x => (if x = 0 then [] else [x - 1]) ++ (if x < 4 then [x + 1] else [])
  score := fun x => match x with
    | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 0

/-- Limit: from state 0, kaizen stops at the local peak 1, below the global peak 3. -/
theorem kaizen_stalls_at_local_peak :
    iter (improve twoPeaks) 10 0 = 1 ∧ LocalOpt twoPeaks 1 ∧
      twoPeaks.score 1 < twoPeaks.score 3 := by
  refine ⟨by decide, ?_, by decide⟩
  intro y hy
  simp [twoPeaks] at hy
  rcases hy with rfl | rfl <;> decide

end Pilot.RE1
```

</details>

<details>
<summary><code>Pilot/SY7.lean</code></summary>

```lean
/-!
# Pilot SY7: Path Dependence (scratch feasibility check, not repo code)

Public definition (Base120 registry v1.0.0): "Acknowledge how early decisions constrain
future options through accumulated consequences".

Reading: the operator traces which early choices narrowed later ones (step 2) and
which consequences can no longer be undone (step 3), and warns against mistaking such
constraints for natural ones (pitfall 1).

Carrier: a deterministic, simplified adoption model in the spirit of Arthur (1989),
whose model is stochastic. Adopters arrive in order; `true` means the adopter prefers
A. Under increasing returns an adopter follows the larger installed base (ties go to
its own preference); under constant returns it follows its preference.
Success: under increasing returns the first lead locks in. Contrast: under constant
returns arrival order does not matter, which gives a test for pitfall 1.
-/

namespace Pilot.SY7

abbrev Arrivals := List Bool

def choose (increasing : Bool) (nA nB : Nat) (prefA : Bool) : Bool :=
  if increasing then (if nB < nA then true else if nA < nB then false else prefA)
  else prefA

def step (increasing : Bool) (s : Nat × Nat) (p : Bool) : Nat × Nat :=
  if choose increasing s.1 s.2 p then (s.1 + 1, s.2) else (s.1, s.2 + 1)

def run (increasing : Bool) (ps : Arrivals) (s : Nat × Nat) : Nat × Nat :=
  ps.foldl (step increasing) s

/-- How many arrivals prefer A and B. -/
def prefCount : Arrivals → Nat × Nat
  | [] => (0, 0)
  | true :: ps => ((prefCount ps).1 + 1, (prefCount ps).2)
  | false :: ps => ((prefCount ps).1, (prefCount ps).2 + 1)

theorem step_false_true (a b : Nat) : step false (a, b) true = (a + 1, b) := by
  simp [step, choose]

theorem step_false_false (a b : Nat) : step false (a, b) false = (a, b + 1) := by
  simp [step, choose]

/-- Constant returns: the outcome is the preference count, whatever the order. -/
theorem constant_returns_counts : ∀ (ps : Arrivals) (a b : Nat),
    run false ps (a, b) = (a + (prefCount ps).1, b + (prefCount ps).2)
  | [], a, b => by simp [run, prefCount]
  | true :: ps, a, b => by
      have ih := constant_returns_counts ps (a + 1) b
      unfold run at ih ⊢
      rw [List.foldl_cons, step_false_true, ih]
      simp only [prefCount]
      congr 1 <;> omega
  | false :: ps, a, b => by
      have ih := constant_returns_counts ps a (b + 1)
      unfold run at ih ⊢
      rw [List.foldl_cons, step_false_false, ih]
      simp only [prefCount]
      congr 1 <;> omega

theorem prefCount_perm {ps qs : Arrivals} (h : ps.Perm qs) :
    prefCount ps = prefCount qs := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [prefCount, ih]
  | swap x y l => cases x <;> cases y <;> simp [prefCount]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Contrast (pitfall 1): under constant returns, any reordering of the same adopters
gives the same outcome. An outcome that changes under reordering is path-dependent,
not natural. -/
theorem constant_returns_order_independent {ps qs : Arrivals} (h : ps.Perm qs)
    (a b : Nat) : run false ps (a, b) = run false qs (a, b) := by
  rw [constant_returns_counts, constant_returns_counts, prefCount_perm h]

/-- Success (step 3): under increasing returns, once A leads, every later adopter
chooses A. -/
theorem lock_in : ∀ (ps : Arrivals) (a b : Nat), b < a →
    run true ps (a, b) = (a + ps.length, b)
  | [], a, b, _ => by simp [run]
  | p :: ps, a, b, h => by
      have hs : step true (a, b) p = (a + 1, b) := by simp [step, choose, h]
      have ih := lock_in ps (a + 1) b (by omega)
      unfold run at ih ⊢
      rw [List.foldl_cons, hs, ih]
      simp only [List.length_cons]
      congr 1 <;> omega

/-- The same three adopters (one prefers A, two prefer B) in two arrival orders. -/
def order1 : Arrivals := [true, false, false]
def order2 : Arrivals := [false, true, false]

/-- Path dependence (step 2): the same population locks into opposite technologies,
decided by the first adopter. -/
theorem path_dependence :
    run true order1 (0, 0) = (3, 0) ∧ run true order2 (0, 0) = (0, 3) := by decide

/-- Contrast: under constant returns both orders give the same split. -/
theorem constant_returns_same :
    run false order1 (0, 0) = (1, 2) ∧ run false order2 (0, 0) = (1, 2) := by decide

/-- Lock-in need not follow the majority: order1 locks into A although most adopters
prefer B. -/
theorem locks_into_minority_preference :
    (prefCount order1).1 < (prefCount order1).2 ∧ run true order1 (0, 0) = (3, 0) := by
  decide

end Pilot.SY7
```

</details>
