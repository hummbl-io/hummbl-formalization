# Hamlet commission pilot: specification

- **Status:** v0.4. The owner approved v0.1 and the v0.2 and v0.3 corrections on
  2026-12-11. v0.4 adds references only. Section 9 lists what changed.
  Independent peer review of v0.4 is pending.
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

> What an agent saw was true when it saw it, but may have changed since. A
> document alone doesn't always show whether its issuer authorized it. Acting
> is safe if the order is checked against the issuer's record in the same step,
> or if an earlier check against that record is tied to the exact document acted
> on. This assumes orders are never revoked.

"Safe" means only that every order carried out was issued. The claim gives two
checks that are enough. It does not say they are the only ones.

In fleet terms, a plan, a review or a permission describes the version someone
observed. The artifact can change, and the artifact alone may not show that it
changed.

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
- That this is the first Lean proof about checking an agent's action before it
  runs. Diefenbach, "A Bounded, Machine-Checkable Governance Kernel for
  Trust-Gated Agent Execution" (2026), reports a Lean 4 theorem that an open
  circuit blocks a spending action before the budget changes. Tether (Sistla and
  others, 2026) enforces stateful agent policies written in Lean 4. H5 is in
  the same family. From their abstracts, neither is about a forged document or
  an issuer's record. Only the abstracts have been read.
- That any HUMMBL service implements this model.
- That an issuer check was possible in the play. Section 3.5 covers this.
- That checking the issuer's record is *necessary* for safety.
- That an order is carried out only once, or that a revoked order is caught.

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
| E1 | Claudius's "sovereign process" to England calls for Hamlet's death | 4.3, "The present death of Hamlet. Do it, England" | 4554–4556 | enacted, textual |
| E2 | Hamlet unsealed the commission and read an order for his own death | 5.2, "to unseal / Their grand commission" | 6002–6010 | reported, textual |
| E3 | Hamlet offers Horatio "the commission" to read | 5.2, "Here's the commission, read it at more leisure" | 6016 | enacted, textual |
| E4 | Hamlet wrote a replacement ordering the bearers' deaths | 5.2, "Devis'd a new commission" | 6026, 6037–6046 | reported, textual |
| E5 | He sealed it with a signet matching the Danish seal | 5.2, "I had my father's signet in my purse" | 6053–6056 | reported, textual |
| E6 | The swap went unnoticed | 5.2, "The changeling never known" | 6057 | reported, textual |
| E7 | England reports Rosencrantz and Guildenstern dead by the King's "commandment" | 5.2, the ambassador | 6678–6679 | enacted as a report, textual |
| E8 | Horatio says the King "never gave commandment for their death" | 5.2 | 6685 | enacted, textual |
| E9 | Claudius learns of Hamlet's return from a letter that does not mention the swap | 4.7 | 5186, 5203–5207 | enacted, textual |
| E10 | Claudius asks whether the letter is "some abuse", then recognizes the handwriting | 4.7 | 5210, 5216 | enacted, textual |
| E11 | England inspected the packet before acting | Our assumption. E7 is consistent with it but does not say it | none | absent, interpretive |
| E12 | A world in which Claudius really ordered the bearers' deaths | none | none | absent, counterfactual |

The swap (E2, E4–E6) is never staged. We know it from Hamlet's account. E1,
E7 and E8 support that account from outside it: Claudius ordered one death,
England reports another, and Horatio, who was offered a commission to read,
denies that the King ordered it. This support is limited: Horatio may be
relying on Hamlet.

Two readings here are ours, and no theorem uses either. The commission in E3 is
the original from E2. The process in E1 was sealed: Claudius says only that
"everything is seal'd and done / That else leans on th'affair" (4544–4545). E2
does say that Hamlet had to unseal the commission.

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

World  = { issued   : List Order                  -- what the issuer authorized
         , packet   : Option Doc                  -- the document in transit
         , done     : List Order                  -- orders carried out
         , tick     : Nat                         -- number of events so far
         , seen     : Agent -> Option (Doc * Nat) -- last contents seen, and when
         , approved : Agent -> Option Doc         -- last document approved
         }

Policy = open | sameStep | split | bound
```

`issued` and `packet` are separate on purpose. The claim is about the gap
between what was authorized and what the document says. `issued` is the
issuer's record.

The **empty world** has `issued` and `done` empty, `packet` absent, `tick` 0,
and `seen` and `approved` absent for every agent.

### 3.2 Events

`step : Policy -> World -> Event -> Option World`. A result of `none` means the
event failed.

| Event | Fails when | Effect | Who sees the contents |
|---|---|---|---|
| `issue o` | Never | Adds `o` to `issued`; `packet` becomes `{order := o, sealed := true}`, replacing any earlier packet | `claudius` |
| `alter a o hasSignet` | No packet | `packet` becomes `{order := o, sealed := hasSignet}` | `a` |
| `inspect a` | No packet | None | `a` |
| `approve a` | No packet, or its order is not in `issued` | `approved a` becomes the packet | `a` |
| `execute a` | No packet, or the policy refuses | Adds the packet's order to `done`; the packet stays | `a` |

`execute a` is refused in these cases, all read from the world just before the
event:

| Policy | `execute a` is refused when |
|---|---|
| `open` | Never |
| `sameStep` | The packet's order is not in `issued` |
| `split` | `approved a` is absent. What was approved is not compared with the packet |
| `bound` | `approved a` is not exactly the current packet |

Rules for every event that succeeds:

- `tick` goes up by one.
- If the last column names agent `b`, `seen b` becomes `(d, t)`, where `d` is
  the packet after the event and `t` is the new `tick`. It replaces what `b`
  saw before.
- Any field not mentioned is unchanged. In particular, `alter` does not touch
  `issued`, `seen` for other agents, or `approved`.

`replay pol es` applies `step pol` to the events of `es` from left to right,
starting from the empty world. If any event fails, the whole replay is `none`.
A world is *reachable* under `pol` when some `es` replays to it.

**History.** `World` does not store past packets. "The packet at tick `t`"
means the packet after replaying the first `t` events of the same list. Since
each successful event adds one, `tick` always equals the number of events.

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
length, so a rule cannot separate them by using the clock. Both replay under
`open`. Under `sameStep`, `play` fails at `execute england`.

### 3.4 Assumptions

| ID | Assumption | Effect if wrong |
|---|---|---|
| A1 | A seal is a yes/no property and a matching signet produces a valid one | H3 and H4 need a richer seal |
| A2 | `issued` only grows, so orders are never revoked | H5 and H7 do not cover revocation, and neither does the claim |
| A3 | Hamlet's account of the swap is accurate | `play` becomes a hypothetical trace; the general theorems still hold |
| A4 | An agent's evidence is the document's contents and seal, and the tick at which it saw them | An outside channel would give England more to go on |
| A5 | Travel, custody and real elapsed time do not matter. Event order and ticks do, and the model keeps both | None expected; no theorem mentions travel, custody or elapsed time |
| A6 | England inspected before acting (E11) | `inspect england` is dropped from both traces; H4 is restated over what `execute` shows England |
| A7 | `approve` and `sameStep` can read the issuer's record exactly as it is at that moment | H5 and H7 say nothing about a delayed or forged record |

### 3.5 Rival readings

| Question | Readings | Treatment |
|---|---|---|
| Did the bearers know what they carried? | Complicit ("they did make love to this employment", 6065) or ignorant | No theorem may use `seen bearers` |
| Is Hamlet a reliable narrator here? | Reliable or self-serving | Covered by A3 |
| Could England have checked with Claudius? | The forged order says "Without debatement further" (6044), and Claudius is dead when the ambassador arrives | H5 shows a check would be *safe*, not that it was *available* |

## 4. Theorems

### 4.1 Targets

| ID | Informal statement | Kind | Rests on |
|---|---|---|---|
| H1 `asOf_sound` | For every policy and event list `es` that replays to `w`: if `w.seen a = (d, t)`, then the first `t` events of `es` replay to a world whose packet is `d` | General | Model only |
| H2 `seen_goes_stale` | Under `open`, `play` replays to a world where Claudius's `seen` entry is `({killHamlet, sealed}, 1)`. That was the packet after event 1 and is not the packet now, and no later event in `play` is by him | Witness | A3 |
| H3 `exclusive_seal_sound` | For every policy: if every `alter` in `es` has `hasSignet = false`, then in the world `es` replays to, a sealed packet's order is in `issued` | General | A1 |
| H4 `no_document_rule` | Under `open`, after the first three events of `play` and of `genuine`, `seen england` is equal, so every function from that entry to yes/no gives the same answer. But `authorized` (below) is true in `genuine` and false in `play` | Impossibility | A1, A4, A6, and E12, which is counterfactual |
| H5 `issuer_checked_safe` | Under `sameStep`, every order in `done` is in `issued`, for every event list that replays | General | A2, A7 |
| H6 `split_check_unsafe` | Under `split`, some event list replays to a world with an order in `done` that is not in `issued` | Counterexample | Hypothetical approval; not in the play |
| H7 `bound_approval_safe` | Under `bound`, every order in `done` is in `issued`, for every event list that replays | General | A2, A7, hypothetical approval |

`authorized w` is true exactly when `w.packet` holds a document whose order is
in `w.issued`. It reads the whole world, not one agent's view.

How the claim maps to the theorems:

| Part of the claim | Theorems |
|---|---|
| What was seen was true then, but may have changed | H1 for "was true", H2 for "may have changed" |
| A document alone doesn't always show authorization | H4, by one matched pair of cases. H3 gives a case where the seal is enough: nobody else has the signet |
| Checked in the same step | H5 |
| Earlier check tied to the exact document | H7. H6 shows why the tie is needed |

**H7 needs both halves.** `approve` must check the issuer's record, and
`execute` must match the approved document. Without the first half, England
can approve the forgery itself and then carry it out. v0.1 left the first half
out, which made its H7 false.

**H5 and H7 do not assume their conclusion.** Their guards constrain one event
at one moment. The theorems say that the result holds for the whole history,
which also needs `issued` never to shrink.

### 4.2 Controls

A theorem is not accepted without its controls. Each is an exact event list
with a required result.

| ID | For | Event list | Policy | Required result |
|---|---|---|---|---|
| C1 | H1 | `[issue killHamlet]` | `open` | `seen claudius = ({killHamlet, sealed}, 1)`, so H1 is not empty |
| C2 | H3 | `[issue killHamlet, inspect england]` | `open` | The hypothesis holds and the packet is sealed, so H3 is not empty |
| C3 | H3 | First two events of `play` | `open` | With the signet allowed, the packet is sealed and its order is not in `issued` |
| C4 | H4 | First three events of `play` and of `genuine` | `open` | `authorized` is false after `play`'s three events and true after `genuine`'s |
| C5 | H5 | `[issue killHamlet, execute england]` | `sameStep` | Replays, with `done = [killHamlet]`, so the policy does not refuse everything |
| C6 | H5 | `play` | `open`, then `sameStep` | Under `open`, carries out an order never issued. Under `sameStep`, fails |
| C7 | H6 | `[issue killHamlet, approve england, alter hamlet killBearers true, execute england]` | `split`, then `bound` | Under `split`, this is H6's witness. Under `bound`, fails |
| C8 | H7 | `[issue killHamlet, approve england, execute england]` | `bound` | Replays, with `done = [killHamlet]` |
| C9 | H7 | `[issue killHamlet, alter hamlet killBearers true, approve england, execute england]` | `bound` | Fails at `approve`. If `approve` skipped the issuer check, it would carry out an order never issued |

H2, H4 and H6 are stated on particular lists, so they cannot be empty.

### 4.3 Expected value

- **H4 is nearly trivial once the traces exist.** Equal observations give
  equal answers. Its value is in showing that both worlds are reachable.
- **H2 and H6 are single examples** and must be described that way.
- **H1, H3, H5 and H7 carry the weight,** because they hold for every event
  list. They are expected to be short inductions, not deep results. H5 is the
  closest to its own guard.

### 4.4 Overlap with open PRs

Read at the heads shown, on 2026-12-11.

| PR and head | Module | Overlap | Treatment |
|---|---|---|---|
| #81 `abcdb648` | `PerspectiveExhibit` | `Indistinguishable`, `Blindspot` and `not_respectsFrame_of_blindspot_split` already give H4's abstract step | Reuse if merged. Do not restate as new |
| #82 `2ccf3200` | `GovernanceGateExhibit` | Accepts bound to an exact head; `stale_head_not_valid` | H7 applies a similar idea to documents. It does not prove H7: receipts there have no issuer. Cite it |
| #82 `2ccf3200` | `GovernanceComposeExhibit` | `guardSystem_trace_preserved`: a step-by-step invariant holds over every event list | H3, H5 and H7 follow this general pattern. If merged, prove them through it and credit it. What is new is the model and its invariants, not the induction |
| #83 `44ea4093` | `ProvenanceLedger` | Detects tampering under collision-freedom | Complementary: there the link fails, here the forged seal passes |
| #84 `98ce0e17` | `FencingLeaseExhibit` | `stale_write_rejected` | Related stale-actor defence. It has no issuer or document |

None of these modules states H1, H3, H5 or H7 for issued orders and documents.
All of `GovernanceComposeExhibit` has been read. Two details matter for reuse:

- Its `step` always returns a state, while ours can fail. To apply
  `guardSystem_trace_preserved`, use `Option World` as the state, keep `none`
  as `none`, and let the invariant hold for `none`.
- Its `shieldStep` refuses an event by staying in the same state. Ours fails
  the whole replay. H5 is therefore not a direct instance of
  `shield_trace_preserved`.

### 4.5 Finite check

A short Python script searched a small copy of this model on 2026-12-11. It
used three agents (Claudius, Hamlet, England) and both orders. It is evidence
that the statements are worth proving. It is not a proof, is not committed,
and admits nothing.

| Checked | Scope | Result |
|---|---|---|
| H1 | Every event list of up to 4 events, all four policies | No violation |
| H3, H5, H7 | Every reachable state, with `tick` and `seen` left out and `issued` and `done` treated as sets | No violation |
| H2, H4, H6 and C1 to C9 | The exact lists above | As required |
| H7 as written in v0.1 | As for H7 | Violated |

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
meaning out of scope. This pilot needs that debate: compiling does not show that
a statement says what was intended. Zhang and others (2026) measured that gap
for machine-translated statements. It ranged from 1.3 to 29.5 percentage points
across eight systems.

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

1. The owner approves this spec. Met on 2026-12-11. v0.2 also needs an
   independent peer accept.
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
| D1 | The claim in 1.1 | Approved as worded in v0.3, replacing the approved v0.1 and v0.2 wordings |
| D2 | Scope of the theorems | H6 and H7 are included. They match how reviews bind to an exact head |
| D3 | Timing | No Lean until #86 is settled |
| D4 | Second exhibit | The Mousetrap (Act 3, scene 2 of the play): evidence that is ambiguous rather than outdated |

## 9. Changes since v0.1

### 9.1 From v0.1 to v0.2

v0.1 was commit `06db4e2d75f4c5f16ed787382378b83e82d0c169`. Two reviews covered
it. `pi` returned adopt, but its transcript shows no examination of the
theorems or the overlapping PRs. A Codex review returned reject with seven
findings.

| Codex finding on v0.1 | Change |
|---|---|
| P1: H7 does not follow from exact-document approval | `approve` now checks the issuer's record; C9 tests it |
| P1: `step`, `seen`, tick timing, failure and the empty world undefined | Defined in 3.1 and 3.2 |
| P1: H1 and H2 depend on those definitions | Restated in 4.1 |
| P1: H6 and H7 use an approval event the model lacks | `approve`, `approved` and the policies added |
| P2: E11 reads as if the text supports it | Labelled as our assumption |
| P2: controls are prose | C1 to C9 give exact lists and results |
| P2: overlap with #82 is conceptual, not a proof | 4.4 corrected, `GovernanceComposeExhibit` added |

Codex also answered that the v0.1 claim was stronger than its theorems. Section
1.1 was reworded, and 4.1 maps each part to a theorem.

### 9.2 From v0.2 to v0.3

v0.2 was commit `2aa554473bf6b697de7553abb964044b967fc54d`. A second Codex
review returned adopt-with-edits with six findings. It judged H1 and H3 to H7
true.

| Codex finding on v0.2 | Change |
|---|---|
| P1: H2 names no policy, and `play` replays only under `open` | H2 and H4 now say `open` |
| P1: the claim speaks of knowledge, and "can't show" is broader than H4 | 1.1 reworded; the mapping in 4.1 says that H4 is one matched pair |
| P2: E1 and E3 say more than their lines | Both reworded; our readings are listed under the table |
| P2: A4 and A5 do not match the model's use of ticks and order | Both corrected |
| P2: C4 uses an undefined rule | `authorized` defined in 4.1 and used in H4 and C4 |
| P2: D4's "3.2" looks like a section of this spec | It meant Act 3, scene 2, and now says so |

### 9.3 From v0.3 to v0.4

v0.3 was commit `466af23736190938962b683eaccc291371292ad9` and was not reviewed.
v0.4 adds related work to 1.4 and 5.3, and completes the reading of
`GovernanceComposeExhibit` in 4.4. The claim, evidence, model, theorems and
controls are unchanged.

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
- [Diefenbach 2026](https://doi.org/10.5281/zenodo.21488065), version
  `d4-kernel-preprint-v2-2026-07-22`, read through its DataCite record
- [Sistla et al. 2026, Tether](https://arxiv.org/abs/2611.25599v1), abstract
- [Zhang et al. 2026, Beyond Compilation](https://arxiv.org/abs/2606.31002v5),
  abstract
- These three were found through the prior-art report in the open PR
  `hummbl-io/agents (internal repo — fleet members only)#2567`, then checked at the records above
- [Folger XML downloads](https://folgerdigitaltexts.org/download/xml.html),
  read through a search summary, not the licence page itself
