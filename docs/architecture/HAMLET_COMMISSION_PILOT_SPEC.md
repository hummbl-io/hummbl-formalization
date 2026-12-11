# Hamlet commission pilot: specification

- **Status:** v0.1, approved by the owner on 2026-12-11. Independent peer review is pending.
  Nothing here is proved, admitted or built.
- **Date:** 2026-12-11
- **Author:** `claude-code`
- **Base:** `main` at `a3d5dd9bde4a7173171f147119c68cdfda632258`
- **Planned module:** `HummblFormalization/HamletCommissionExhibit.lean`

Lean cannot verify *Hamlet*. It can verify what follows from our encoding of
it. This pilot encodes one plot thread, the forged commission, and uses it to
test a HUMMBL claim about acting on shared state.

## 1. Claim

### 1.1 The claim under test

> A belief about shared state can go stale without its holder making a
> mistake. Rechecking helps only if it reaches an authoritative source and
> stays valid through the action. Re-reading a forged document is not enough.

In fleet terms, a plan, a review or a permission is only known to be true as
of the version someone observed. The artifact can change, and the artifact
alone may not show that it changed.

### 1.2 Why this plot thread

Claudius seals an order to England to kill Hamlet. Hamlet replaces it at sea
with an order to kill the bearers, and reseals it with a matching signet.
England carries out the replacement, and its ambassador still calls it the
King's commandment. The document looks right, and what it says is not what
its issuer authorized.

### 1.3 Where the claim came from

The owner supplied this statement, attributed to `devin` in another session:

> "In a multi-agent fleet it is a continuously decaying, contested model of
> reality. The agent's job is not merely to pick the easiest valuable item; it
> is to keep the ladder truthful while other agents are changing the truth
> underneath it."

It is motivation, not evidence. The source session has not been located. This
spec also narrows it: no agent can keep a model truthful about changes it
cannot observe, so the claim is about what a check can and cannot establish.

### 1.4 Not claimed

- That Lean proves anything about Shakespeare's intent or the play's meaning.
- That this is the first formal treatment of narrative. Bosser, Courtieu,
  Forest and Cavazza, "Structural Analysis of Narratives with the Coq Proof
  Assistant" (ITP 2011), is earlier work. Only its abstract-level description
  has been read for this draft.
- That any HUMMBL service implements this model.
- That an issuer check was possible in the play. Section 3.5 covers this.

### 1.5 Stop conditions

Stop, and record the result instead of building further, if any of these hold:

1. H1 and H3 (section 4) turn out to be restatements of theorems already on
   `main` or in an open PR.
2. A theorem needs a hypothesis that assumes its conclusion.
3. An independent peer reviewer rejects the encoding of a load-bearing event and no
   alternative reading supports the theorem.

## 2. Source and evidence

### 2.1 Text of record

| Field | Value |
|---|---|
| Text | Project Gutenberg eBook #1524, *Hamlet* |
| Retrieved | 2026-12-11, `https://www.gutenberg.org/cache/epub/1524/pg1524.txt` |
| SHA-256 | `31584c19795779431b5933499a45b9cecb03e8c246b6ea7e245a2b6d65e8e784` |
| Encoding | UTF-8, CRLF line endings |
| Line numbers | 1-based, over the whole downloaded file including its header |
| Known gap | The file header does not name the underlying print edition |

Gutenberg updates files in place, so the hash is the identity and the URL is
only a pointer. Do not commit the full text. Commit the hash, the line numbers
and short quotations. Redistributing the file itself is subject to Gutenberg's
trademark licence.

**Cross-check text:** Project Gutenberg #2265, an old-spelling text, SHA-256
`bd76be6c0fcc7d3b511729ddebb6cf121a517e14016db4b4b1f1e4f6f24445b3`.
Every load-bearing passage below was also found there, apart from spelling and
minor wording. Neither file has been compared with a Second Quarto or First
Folio facsimile, so this spec makes no claim about those editions.

The Folger edition is not used. Its download page describes the files as free
for non-commercial use, and this repository is proprietary.

### 2.2 Evidence tags

Each fact carries one value from each column.

| Staging | Meaning |
|---|---|
| `enacted` | Happens or is spoken on stage by the person it concerns |
| `reported` | A character says it happened elsewhere |
| `absent` | Not in the text |

| Standing | Meaning |
|---|---|
| `textual` | The words state it |
| `interpretive` | A reading the words allow but do not force |
| `counterfactual` | Added by us to compare with the play |

### 2.3 Evidence ledger

| ID | Fact | Where | Lines | Tags |
|---|---|---|---|---|
| E1 | Claudius's sealed process orders Hamlet's death | 4.3, "The present death of Hamlet. Do it, England" | 4544, 4554–4556 | enacted, textual |
| E2 | Hamlet unsealed the commission and read an order for his own death | 5.2, "to unseal / Their grand commission" | 6002–6010 | reported, textual |
| E3 | Hamlet gives Horatio the original commission | 5.2, "Here's the commission, read it at more leisure" | 6016 | enacted, textual |
| E4 | Hamlet wrote a replacement ordering the bearers' deaths | 5.2, "Devis'd a new commission" | 6026, 6037–6046 | reported, textual |
| E5 | He sealed it with a signet matching the Danish seal | 5.2, "I had my father's signet in my purse" | 6053–6056 | reported, textual |
| E6 | The swap went unnoticed | 5.2, "The changeling never known" | 6057 | reported, textual |
| E7 | England reports Rosencrantz and Guildenstern dead by the King's "commandment" | 5.2, the ambassador | 6678–6679 | enacted as a report, textual |
| E8 | Horatio says the King "never gave commandment for their death" | 5.2 | 6685 | enacted, textual |
| E9 | Claudius learns of Hamlet's return from a letter that does not mention the swap | 4.7 | 5186, 5203–5207 | enacted, textual |
| E10 | Claudius asks whether the letter is "some abuse", then recognizes the handwriting | 4.7 | 5210, 5216 | enacted, textual |
| E11 | England inspected the packet before acting | Presumed by E7 | none | absent, interpretive |
| E12 | A world in which Claudius really ordered the bearers' deaths | none | none | absent, counterfactual |

The swap (E2, E4–E6) is never staged. We know it from Hamlet's account. E1,
E7 and E8 support that account from outside it: Claudius ordered one death,
England carried out another, and Horatio, who was handed the original, denies
that the King ordered it. Horatio may still be relying on Hamlet.

### 2.4 Excluded passage

3.4, "There's letters seal'd" (#1524 lines 4255–4259), was not found in
#2265. No theorem may depend on it.

## 3. Model

This section is design notation. It has not been elaborated by Lean.

### 3.1 Types

```text
Agent  = claudius | hamlet | bearers | england | horatio
Order  = killHamlet | killBearers
Doc    = { order : Order, sealed : Bool }

World  = { issued : List Order                  -- what the issuer authorized
         , packet : Option Doc                  -- the document in transit
         , done   : List Order                  -- orders carried out
         , tick   : Nat                         -- number of events so far
         , seen   : Agent -> Option (Doc * Nat) -- last contents seen, and when
         }
```

`issued` and `packet` are separate on purpose. The claim is about the gap
between what was authorized and what the document says.

### 3.2 Events

| Event | Effect | Who sees the contents |
|---|---|---|
| `issue o` | Adds `o` to `issued`; `packet` becomes `{o, sealed}` | `claudius` |
| `alter a o hasSignet` | `packet` becomes `{o, sealed := hasSignet}`; `issued` is unchanged | `a` |
| `inspect a` | None | `a` |
| `execute a` | Adds the packet's order to `done` | `a` |

Every event adds one to `tick`. `alter`, `inspect` and `execute` fail when
there is no packet. `replay` folds `step` over a list of events from an empty
world, and a world is *reachable* when some event list replays to it.

This follows the event-replay pattern in `hummbl-tiny-stories`
(`lean/TinyStories.lean`), where an observation can be stale in a valid state.
That model has only move and observe events, so this is a new carrier, not an
import.

### 3.3 Traces

```text
play     = [ issue killHamlet,  alter hamlet killBearers true, inspect england, execute england ]
genuine  = [ issue killBearers, inspect claudius,              inspect england, execute england ]
```

`play` encodes E1, E4, E5, E11 and E7. `genuine` is E12. The two have equal
length, so a rule cannot separate them by using the clock.

### 3.4 Assumptions

| ID | Assumption | Effect if wrong |
|---|---|---|
| A1 | A seal is a yes/no property and a matching signet produces a valid one | H3 and H4 need a richer seal |
| A2 | `issued` only grows, so orders are never revoked | H5 and H7 do not cover revocation |
| A3 | Hamlet's account of the swap is accurate | `play` becomes a hypothetical trace; the general theorems still hold |
| A4 | An agent's evidence is the document's contents and seal | An outside channel would give England more to go on |
| A5 | Travel, custody and timing do not matter | None expected; no theorem mentions them |
| A6 | England inspected before acting (E11) | `inspect england` is dropped; H4 is restated over `execute` |

### 3.5 Rival readings

| Question | Readings | Treatment |
|---|---|---|
| Did the bearers know what they carried? | Complicit ("they did make love to this employment", 6065) or ignorant | No theorem may use `seen bearers` |
| Is Hamlet a reliable narrator here? | Reliable or self-serving | Covered by A3 |
| Could England have checked with Claudius? | The forged order says "Without debatement further" (6044), and Claudius is dead when the ambassador arrives | H5 shows a check would be *safe*, not that it was *available* |

## 4. Theorems

### 4.1 Targets

| ID | Informal statement | Kind |
|---|---|---|
| H1 `asOf_sound` | In every reachable world, if an agent last saw contents `d` at tick `t`, the packet held `d` at tick `t` | General |
| H2 `seen_goes_stale` | In `play`, what Claudius last saw was true when he saw it and is false after the swap, with no event by him in between | Witness |
| H3 `exclusive_seal_sound` | If no alteration has the signet, every sealed packet in a reachable world carries an issued order | General |
| H4 `no_document_rule` | No yes/no rule on England's observation (contents, seal and tick) accepts `genuine` and rejects `play` | Impossibility |
| H5 `issuer_checked_safe` | If `execute` runs only when the order is in `issued`, checked in the same step, then everything in `done` was issued, for every event list | General |
| H6 `split_check_unsafe` | If the check is a separate earlier event, some event list executes an order that was never issued | Counterexample |
| H7 `bound_approval_safe` | If approval is tied to the exact document checked, and `execute` requires the packet to equal it, safety returns | General |

H1 to H3 cover the claim's first sentence and the limits of a seal. H4 covers
its last sentence. H5 to H7 cover "an authoritative source" and "stays valid
through the action". H6 and H7 each extend the model with an approval event.

### 4.2 Controls

A theorem is not accepted without its control.

| Theorem | Control |
|---|---|
| H1 | Some agent in a reachable world has actually seen something |
| H3 | `play` breaks the conclusion once the no-signet hypothesis is dropped |
| H4 | A rule that can also read `issued` does separate the two traces |
| H5, H7 | The guarded policy still executes a genuinely issued order, so it is not safe merely by refusing everything |
| H6 | The same event list is blocked under H7's policy |

### 4.3 Expected value

- **H4 is nearly trivial once the traces exist.** Equal observations give
  equal answers. Its value is in showing that both worlds are reachable.
- **H2 and H6 are single examples** and must be described that way.
- **H1, H3, H5 and H7 carry the weight,** because they hold for every event
  list. They are expected to be short inductions, not deep results.

### 4.4 Overlap with open PRs

Read at the heads shown, on 2026-12-11.

| PR and head | Module | Overlap | Treatment |
|---|---|---|---|
| #81 `abcdb648` | `PerspectiveExhibit` | `Indistinguishable`, `Blindspot` and `not_respectsFrame_of_blindspot_split` already give H4's abstract step | Reuse if merged. Do not restate as new |
| #82 `2ccf3200` | `GovernanceGateExhibit` | Accepts bound to an exact head; `stale_head_not_valid` | H7 is the document version of the same idea. Cite it |
| #83 `44ea4093` | `ProvenanceLedger` | Detects tampering under collision-freedom | Complementary: there the link fails, here the forged seal passes |
| #84 `98ce0e17` | `FencingLeaseExhibit` | `stale_write_rejected` | Related stale-actor defence. It has no issuer or document |

`ProvenanceLedger` and `GovernanceGateExhibit` were read in part (about the
first 190 and 150 lines). Both must be read in full before H7 is frozen.

## 5. Admission

### 5.1 Rules

- Init-only. No Mathlib, PhysLib or Foundation import.
- Toolchain: the repository pin, currently `leanprover/lean4:v4.34.1`.
- No `sorry`, `axiom`, `partial`, `unsafe` or `native_decide`.
- Each theorem has a claim in `research/claims-index.json` with the prefix
  `hamlet.`, a frozen statement and a recorded axiom list.
- The module header states what the module is not, as existing exhibits do.

### 5.2 Files the build phase would add or change

| Path | Purpose |
|---|---|
| `HummblFormalization/HamletCommissionExhibit.lean` | Model, theorems and controls |
| `research/hamlet-commission/PROVENANCE.md` | Section 2 ledger, kept with the claims |
| `research/hamlet-commission/admitted.json` | Frozen statements |
| `research/claims-index.json` | `hamlet.*` claims |
| `scripts/seed_lab/admit.py` | Register the manifest |
| CI workflows | Add the module to the Init-only build list |

### 5.3 Semantic review

`semantic_review` stays `pending` until an independent peer reviewer from another model
lineage answers these questions. The Base120 review protocol puts debate about
meaning out of scope. This pilot needs that debate.

1. Does each event match its ledger row and tags?
2. Does any theorem depend on an interpretive or counterfactual fact without
   saying so?
3. Would the theorem still be interesting with the characters' names removed?
4. Does any hypothesis assume the conclusion?
5. Is the claim text no stronger than the Lean statement?

### 5.4 Wolfram

Wolfram is not used in this pilot. The model is small and finite, and the
theorems are not arithmetic. If a later exhibit needs it, use `hummbl-wolfram`,
which already handles provenance, caching and call budgets. Send public text
only, never repository contents, and never make it a required check.

## 6. Build gates

Lean work starts only when all of these hold:

1. The owner approves this spec. Met on 2026-12-11.
2. PR #86 is merged or closed. It changes statement identity from v0.1 to v0.2
   and rewrites `admit.py`, so freezing earlier would mean freezing twice.
3. The owner or reviewers settle whether #81 will merge. If not, H4 uses a
   local lemma that credits #81.
4. Every "as of" fact in section 7 has been rechecked.

Then, with a review pause after each step: evidence ledger, model and traces,
general theorems, controls, admission.

## 7. As-of facts

This spec is subject to its own claim. These were true when observed and must
be rechecked at the source before anyone acts on them.

| Fact | Observed | Recheck |
|---|---|---|
| `main` is `a3d5dd9b` | 2026-12-11 | `git ls-remote origin refs/heads/main` |
| #86 is open at `b518e00c` with merge conflicts | 2026-12-11 | `gh pr view 86 --json state,mergeStateStatus,headRefOid` |
| #81–#84 are open and mergeable at the heads in 4.4 | 2026-12-11 | `gh pr view <n> --json state,mergeStateStatus,headRefOid` |
| Toolchain pin is v4.34.1 | 2026-12-11 | `lean-toolchain` |
| Gutenberg #1524 matches the hash in 2.1 | 2026-12-11 | Download and hash |

## 8. Owner decisions

Approved by the owner in session on 2026-12-11.

| # | Decision | Outcome |
|---|---|---|
| D1 | The claim in 1.1 | Approved as worded |
| D2 | Scope of the theorems | H6 and H7 are included. They match how reviews bind to an exact head |
| D3 | Timing | No Lean until #86 is settled |
| D4 | Second exhibit | The Mousetrap (3.2): evidence that is ambiguous rather than outdated |

## Verification receipt

Commands run on 2026-12-11 for the GitHub state above.

| Claim | Command | Key output |
|---|---|---|
| Base commit | `git ls-remote origin refs/heads/main` | `a3d5dd9bde4a7173171f147119c68cdfda632258` |
| Open PR state | `gh pr list --repo hummbl-io/hummbl-formalization --state open --json number,mergeStateStatus,headRefOid` | #81–#84 `CLEAN`; #86 `DIRTY`, head `b518e00c` |
| #86 identity change | `git diff a3d5dd9 b518e00c -- research/seed-lab/CONTRACT.md` | `statement-identity.v0.1` to `v0.2` |
| #81–#84 contents | `gh api repos/hummbl-io/hummbl-formalization/contents/<module>?ref=<head>` | Declarations named in 4.4 |

**Citation gate status:** NOT TRIGGERED — no local-model output was used.

External sources:

- [Project Gutenberg #1524](https://www.gutenberg.org/ebooks/1524)
- [Project Gutenberg #2265](https://www.gutenberg.org/ebooks/2265)
- [Bosser et al. 2011](https://research.tees.ac.uk/en/publications/structural-analysis-of-narratives-with-the-coq-proof-assistant/)
- [Folger XML downloads](https://folgerdigitaltexts.org/download/xml.html),
  read through a search summary, not the licence page itself
