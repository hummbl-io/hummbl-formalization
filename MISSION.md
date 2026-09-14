# Mission

**Primary mission: Make HUMMBL checkable in Lean 4.**

This repository exists so HUMMBL ideas can be written as typed objects
and then **proved, refuted, or left explicitly open**. That is the whole
job. Lean 4 is the medium. HUMMBL is the subject — all of it, not one
paper and not “governance invariants.”

Anything that belongs to HUMMBL and can be given a type is in scope:
Transformation algebra, agency, governance *when stated as theorems*,
Seed Lab, and later work that does not exist yet. Named sources (Ashby,
Wissner-Gross, McShea, and others) are optional modules. They are not
the mission.

## Serves the mission

A contribution serves the mission if it does at least one of these:

1. Adds a HUMMBL definition Lean can elaborate.
2. Checks a claim (proof or counterexample).
3. Records an open question without pretending it is checked.

## Does not serve the mission

A contribution does not serve the mission if it:

- Treats a paper, person, or slogan as the reason the repository exists
- Prints a banner and calls that verification
- Moves a HUMMBL thesis from prose into Lean names without a theorem
- Uses `sorry`, unused hypotheses, or tautologies to look like results

The current McShea and Ashby–WG files are early inhabitants. Seed Lab
is a planned use. Neither is the mission. The mission is the Lean 4
checkable form of HUMMBL.
