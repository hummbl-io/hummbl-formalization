/-
# McShea-style predicates (definitional unpacking)

This module records small predicates inspired by McShea's discussion of
persistence, plasticity, and goal-directedness. It does **not** prove
McShea's empirical criterion, and it does not transfer any harness
measurements.

Honest scope:

- `GoalDirected` is “every start reaches the target.”
- `Plastic'` is that same reach-condition plus `starts.length ≥ 2`.
  `goalDirected_of_plastic'` is definitional.
- Pairwise `Plastic` only talks about distinct pairs. Combined with
  “every start has a distinct partner,” it implies `GoalDirected`.
- `Persistent` is defined and unused by the theorems below. It is not
  silently passed as a load-bearing hypothesis.

Named after what the statements prove, not after a doctrine they
aspire to formalize.
-/

namespace HummblFormalization.McShea

abbrev State := String
abbrev Time := Nat
def Trajectory := Time → State

structure Target where
  state : State

structure StartConfig where
  state : State

/-- Deterministic “stays at the initial state.” Unused below. -/
def Persistent (traj : Trajectory) (n : Nat) : Prop :=
  ∀ t : Nat, t < n → traj t = traj 0

/-- Pairwise: distinct starts each hit the target. -/
def Plastic (target : Target)
    (starts : List StartConfig)
    (run : StartConfig → Trajectory)
    (n : Nat) : Prop :=
  starts.length ≥ 2 ∧
  ∀ s₁ ∈ starts, ∀ s₂ ∈ starts, s₁ ≠ s₂ →
    ∃ t₁ < n, ∃ t₂ < n,
      (run s₁) t₁ = target.state ∧ (run s₂) t₂ = target.state

/-- Every start reaches the target. -/
def GoalDirected (target : Target)
    (starts : List StartConfig)
    (run : StartConfig → Trajectory)
    (n : Nat) : Prop :=
  ∀ s ∈ starts, ∃ t < n, (run s) t = target.state

/-- Reach-condition plus at least two starts. The reach half **is**
    `GoalDirected`. -/
def Plastic' (target : Target)
    (starts : List StartConfig)
    (run : StartConfig → Trajectory)
    (n : Nat) : Prop :=
  starts.length ≥ 2 ∧
  GoalDirected target starts run n

/-- Definitional: the reach half of `Plastic'` is `GoalDirected`. -/
theorem goalDirected_of_plastic'
    (target : Target)
    (starts : List StartConfig)
    (run : StartConfig → Trajectory)
    (n : Nat)
    (h : Plastic' target starts run n) :
    GoalDirected target starts run n :=
  h.right

/-- Pairwise hits plus a distinct partner for every start imply
    every start hits. Persistence is not used. -/
theorem goalDirected_of_plastic_pairs
    (target : Target)
    (starts : List StartConfig)
    (run : StartConfig → Trajectory)
    (n : Nat)
    (h_plastic : Plastic target starts run n)
    (h_distinct : ∀ s ∈ starts, ∃ s' ∈ starts, s' ≠ s) :
    GoalDirected target starts run n := by
  intro s hs
  obtain ⟨_, h_conv⟩ := h_plastic
  obtain ⟨s', hs'_in, hs'_ne⟩ := h_distinct s hs
  obtain ⟨t₁, ht₁, _, _, h₁, _⟩ := h_conv s hs s' hs'_in hs'_ne.symm
  exact ⟨t₁, ht₁, h₁⟩

end HummblFormalization.McShea
