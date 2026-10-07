/-
# Inversion exhibit — parity-faithful vs parity-forgetting encoding

DRAFT for the IN-family (Inversion) deepening wave. Not yet imported by
`HummblFormalization.lean` or the `Base120` aggregator; claim texts and
provenance live in `research/inversion-exhibit/PROVENANCE.md`.

Mined from the arXiv math new-listing of 2026-10-07 (both submitted
2026-10-06):

- arXiv:2610.08676 (math.NA; Moore-Penrose inverses): where a true
  inverse does not exist, only a generalized inverse is available. Here:
  parity-forgetting `half` admits no total left inverse at all —
  the strongest form of that failure, on `Nat`, constructively.
- arXiv:2610.08697 (math.OC; exact linearization of flat systems):
  an invertible change of variables recovers the original state in both
  directions. Here: parity-faithful `encode`/`decode` are total inverses
  of each other, both directions proved.

## What this is NOT

- Not the Algebra of Thought, not a `World → World` transformation,
  and not the IN1 "Subtractive Thinking" heuristic. The halving exhibit
  is a candidate carrier for the subtractive/lossy direction of the IN
  family; encoding IN1's model content is future work.
- Not a Matlib or matrix result: Moore-Penrose and flat-system
  linearization supply the *shape* of the claim (invertibility vs
  generalized-inverse failure), not its statement. The statements here
  are about `Nat` encodings only.

## What this IS

Three kernel-checked Init-only statements: one encoding is invertible
in both directions; one encoding admits no total left inverse. No
`sorry`, `axiom`, `partial`, or `unsafe`.
-/
import Init

namespace HummblFormalization.InversionExhibit

/- ## Parity-faithful encoding: invertible in both directions -/

/-- Split `n` into quotient and parity bit. No information is dropped. -/
def encode (n : Nat) : Nat × Bool :=
  (n / 2, n % 2 == 1)

/-- Reassemble a quotient and parity bit into a number. -/
def decode (p : Nat × Bool) : Nat :=
  2 * p.1 + if p.2 then 1 else 0

/-- Exact reconstruction, forward direction: decoding an encoding
recovers the input. -/
theorem decode_encode (n : Nat) : decode (encode n) = n := by
  have hdm : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [encode, decode, h]
    omega
  · simp [encode, decode, h]
    omega

/-- Exact reconstruction, backward direction: encoding a decoding
recovers the pair. -/
theorem encode_decode (p : Nat × Bool) : encode (decode p) = p := by
  obtain ⟨q, b⟩ := p
  by_cases hb : b = true
  · simp [encode, decode, hb]
    omega
  · simp [encode, decode, hb]

/- ## Parity-forgetting encoding: no total left inverse -/

/-- Halve, discarding the parity bit. Information is dropped. -/
def half (n : Nat) : Nat := n / 2

/-- No total function reconstructs every `n` from `half n`: both `0`
and `1` halve to `0`, so any candidate `g` must send `0` to two
different values. The Moore-Penrose direction (arXiv:2610.08676):
where inversion fails, no inverse exists to be computed — on this
carrier not even a generalized one. -/
theorem no_left_inverse_half :
    ¬ ∃ g : Nat → Nat, ∀ n, g (half n) = n := by
  rintro ⟨g, hg⟩
  have h0 : g 0 = 0 := hg 0
  have h1 : g 0 = 1 := hg 1
  omega

end HummblFormalization.InversionExhibit
