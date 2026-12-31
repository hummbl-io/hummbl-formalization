import Init

/-!
# Causal clock exhibit — Lamport clock condition, vector-clock join semilattice, and concurrency

Formalization exhibit for HUMMBL multi-host fleet causal ordering (`MISSION.md`:
"governance *when stated as theorems*"). Models both scalar Lamport logical
clocks (`lamportTick`, `lamportReceive`, `HappensBefore`) and arbitrary-dimension
vector clocks (`VClock n := Fin n → Nat`) with pointwise partial order (`vcLe`),
strict causal dominance (`vcLt`), coordinatewise merge (`vcJoin`), receive
updates (`vcReceive`), and concurrency (`vcConcurrent`).

## Main results

1. **Lamport logical clock monotonicity & clock condition**: `lamportTick` and
   `lamportReceive` strictly advance timestamps (`lamportTick_strict`,
   `lamportReceive_gt_local`, `lamportReceive_gt_remote`), `lamportReceive` is
   symmetric (`lamportReceive_comm`), and in any locally clock-consistent causal
   graph, transitive `HappensBefore` strictly orders timestamps
   (`lamport_clock_condition`), enforcing irreflexivity and asymmetry
   (`happensBefore_irrefl`, `happensBefore_asymm`).
2. **Vector-clock partial order & join semilattice**: `vcLe` is reflexive,
   transitive, and pointwise antisymmetric (`vcLe_refl`, `vcLe_trans`,
   `vcLe_antisymm_pt`) with bottom `vcZero` (`vcZero_le`); `vcJoin` is a
   pointwise commutative, associative, idempotent least upper bound
   (`vcJoin_ge_left`, `vcJoin_ge_right`, `vcJoin_lub`, `vcJoin_comm_pt`,
   `vcJoin_assoc_pt`, `vcJoin_idem_pt`).
3. **Strict causal progress of vector-clock events**: local `vcTick` strictly
   advances the vector clock (`vcTick_strict`), and `vcReceive` strictly
   dominates both the local predecessor (`vcReceive_strict_local`) and the
   sender's timestamp (`vcReceive_strict_remote`), where `vcLt` is a strict
   partial order (`vcLt_irrefl`, `vcLt_trans`, `vcLt_asymm`).
4. **Incomparability / concurrency witness**: for `n = 2`, distinct local ticks
   on nodes `0` and `1` produce incomparable vector clocks
   (`concurrent_two_node_witness`), separating true causal concurrency from
   scalar Lamport tie-breaking.

## What this is NOT

* Not an NTP/PTP wall-clock synchronizer, Hybrid Logical Clock (HLC) library,
  or network RPC transport implementation.
* Not a claim that any sibling mesh daemon compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.CausalClockExhibit

-------------------------------------------------------------------------------
-- Local zero-axiom arithmetic helpers
-------------------------------------------------------------------------------

/-- Structural equality on `Nat`, 4-arm exhaustive with zero axioms. -/
def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

private theorem natEq_refl (a : Nat) : natEq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

/-- Structural `a ≤ b` test on `Nat`, zero axioms. -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private theorem natLeBool_true_iff (a b : Nat) : natLeBool a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => exact ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_succ_le_zero a' h)⟩
    | succ b' =>
      exact ⟨fun h => Nat.succ_le_succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.le_of_succ_le_succ h)⟩

private theorem natLeBool_false_iff (a b : Nat) : natLeBool a b = false ↔ b < a := by
  induction a generalizing b with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero b h)⟩
  | succ a' ih =>
    cases b with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ a', fun _ => rfl⟩
    | succ b' =>
      exact ⟨fun h => Nat.succ_lt_succ ((ih b').mp h),
             fun h => (ih b').mpr (Nat.lt_of_succ_lt_succ h)⟩

/-- Structural maximum of two natural numbers, zero axioms. -/
def natMax (a b : Nat) : Nat :=
  match natLeBool a b with
  | true => b
  | false => a

private theorem natMax_ge_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : natLeBool a b with
  | true => exact (natLeBool_true_iff a b).mp h
  | false => exact Nat.le_refl a

private theorem natMax_ge_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : natLeBool a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt ((natLeBool_false_iff a b).mp h)

private theorem natMax_lub {a b x : Nat} (ha : a ≤ x) (hb : b ≤ x) : natMax a b ≤ x := by
  unfold natMax
  cases natLeBool a b with
  | true => exact hb
  | false => exact ha

private theorem natMax_comm (a b : Nat) : natMax a b = natMax b a :=
  Nat.le_antisymm
    (natMax_lub (natMax_ge_right b a) (natMax_ge_left b a))
    (natMax_lub (natMax_ge_right a b) (natMax_ge_left a b))

private theorem natMax_assoc (a b c : Nat) : natMax (natMax a b) c = natMax a (natMax b c) :=
  Nat.le_antisymm
    (natMax_lub
      (natMax_lub (natMax_ge_left a (natMax b c))
        (Nat.le_trans (natMax_ge_left b c) (natMax_ge_right a (natMax b c))))
      (Nat.le_trans (natMax_ge_right b c) (natMax_ge_right a (natMax b c))))
    (natMax_lub
      (Nat.le_trans (natMax_ge_left a b) (natMax_ge_left (natMax a b) c))
      (natMax_lub
        (Nat.le_trans (natMax_ge_right a b) (natMax_ge_left (natMax a b) c))
        (natMax_ge_right (natMax a b) c)))

private theorem natMax_idem (a : Nat) : natMax a a = a :=
  Nat.le_antisymm (natMax_lub (Nat.le_refl a) (Nat.le_refl a)) (natMax_ge_left a a)

-------------------------------------------------------------------------------
-- 1. Lamport logical clocks & causal happens-before consistency
-------------------------------------------------------------------------------

/-- Local event tick advancing a scalar Lamport clock by `1`. -/
def lamportTick (c : Nat) : Nat := c + 1

/-- Message-receive rule: `max(local, remote) + 1`. -/
def lamportReceive (localClock remoteClock : Nat) : Nat :=
  natMax localClock remoteClock + 1

theorem lamportTick_strict (c : Nat) : c < lamportTick c :=
  Nat.lt_succ_self c

theorem lamportReceive_gt_local (localClock remoteClock : Nat) :
    localClock < lamportReceive localClock remoteClock :=
  Nat.lt_succ_of_le (natMax_ge_left localClock remoteClock)

theorem lamportReceive_gt_remote (localClock remoteClock : Nat) :
    remoteClock < lamportReceive localClock remoteClock :=
  Nat.lt_succ_of_le (natMax_ge_right localClock remoteClock)

theorem lamportReceive_comm (a b : Nat) : lamportReceive a b = lamportReceive b a :=
  congrArg Nat.succ (natMax_comm a b)

/-- Causal event graph equipped with a locally clock-consistent scalar timestamp. -/
structure CausalGraph where
  ts : Nat → Nat
  edge : Nat → Nat → Prop
  clock_consistent : ∀ a b, edge a b → ts a < ts b

/-- Transitive Lamport happens-before relation over a `CausalGraph`. -/
inductive HappensBefore (g : CausalGraph) : Nat → Nat → Prop where
  | single {a b : Nat} : g.edge a b → HappensBefore g a b
  | trans {a b c : Nat} : HappensBefore g a b → HappensBefore g b c → HappensBefore g a c

/-- Lamport Clock Condition: `a → b` implies `ts(a) < ts(b)`. -/
theorem lamport_clock_condition (g : CausalGraph) {a b : Nat} (h : HappensBefore g a b) :
    g.ts a < g.ts b := by
  induction h with
  | single he => exact g.clock_consistent _ _ he
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem happensBefore_irrefl (g : CausalGraph) (a : Nat) : ¬ HappensBefore g a a := fun h =>
  Nat.lt_irrefl (g.ts a) (lamport_clock_condition g h)

theorem happensBefore_asymm (g : CausalGraph) {a b : Nat}
    (hab : HappensBefore g a b) (hba : HappensBefore g b a) : False :=
  Nat.lt_irrefl (g.ts a) (Nat.lt_trans (lamport_clock_condition g hab) (lamport_clock_condition g hba))

-------------------------------------------------------------------------------
-- 2. Fixed-dimension vector clocks & join semilattice
-------------------------------------------------------------------------------

/-- `n`-node vector clock mapping each node index `Fin n` to its logical counter. -/
abbrev VClock (n : Nat) := Fin n → Nat

/-- Pointwise equality of vector clocks (zero-axiom alternative to `funext`). -/
def vcEq {n : Nat} (u v : VClock n) : Prop :=
  ∀ i : Fin n, u i = v i

/-- Pointwise partial order: `u ≤ v` iff `u i ≤ v i` at every node `i`. -/
def vcLe {n : Nat} (u v : VClock n) : Prop :=
  ∀ i : Fin n, u i ≤ v i

/-- Strict vector-clock dominance: `u ≤ v` and strictly smaller at some node `i`. -/
def vcLt {n : Nat} (u v : VClock n) : Prop :=
  vcLe u v ∧ ∃ i : Fin n, u i < v i

/-- Concurrency (causal incomparability): neither `u ≤ v` nor `v ≤ u`. -/
def vcConcurrent {n : Nat} (u v : VClock n) : Prop :=
  ¬ vcLe u v ∧ ¬ vcLe v u

/-- Origin vector clock with all coordinates initialized to `0`. -/
def vcZero {n : Nat} : VClock n := fun _ => 0

/-- Coordinatewise join (merge) of two vector clocks. -/
def vcJoin {n : Nat} (u v : VClock n) : VClock n :=
  fun i => natMax (u i) (v i)

/-- Local tick at node `self`: increments coordinate `self` by `1`. -/
def vcTick {n : Nat} (self : Fin n) (v : VClock n) : VClock n :=
  fun i =>
    match natEq i.val self.val with
    | true => v i + 1
    | false => v i

/-- Receive update at node `self`: coordinatewise join followed by local tick. -/
def vcReceive {n : Nat} (self : Fin n) (localV remoteV : VClock n) : VClock n :=
  vcTick self (vcJoin localV remoteV)

theorem vcLe_refl {n : Nat} (v : VClock n) : vcLe v v :=
  fun i => Nat.le_refl (v i)

theorem vcLe_trans {n : Nat} {u v w : VClock n} (huv : vcLe u v) (hvw : vcLe v w) :
    vcLe u w :=
  fun i => Nat.le_trans (huv i) (hvw i)

theorem vcLe_antisymm_pt {n : Nat} {u v : VClock n} (huv : vcLe u v) (hvu : vcLe v u) :
    vcEq u v :=
  fun i => Nat.le_antisymm (huv i) (hvu i)

theorem vcZero_le {n : Nat} (v : VClock n) : vcLe vcZero v :=
  fun i => Nat.zero_le (v i)

theorem vcJoin_ge_left {n : Nat} (u v : VClock n) : vcLe u (vcJoin u v) :=
  fun i => natMax_ge_left (u i) (v i)

theorem vcJoin_ge_right {n : Nat} (u v : VClock n) : vcLe v (vcJoin u v) :=
  fun i => natMax_ge_right (u i) (v i)

theorem vcJoin_lub {n : Nat} {u v w : VClock n} (hu : vcLe u w) (hv : vcLe v w) :
    vcLe (vcJoin u v) w :=
  fun i => natMax_lub (hu i) (hv i)

theorem vcJoin_comm_pt {n : Nat} (u v : VClock n) : vcEq (vcJoin u v) (vcJoin v u) :=
  fun i => natMax_comm (u i) (v i)

theorem vcJoin_assoc_pt {n : Nat} (u v w : VClock n) :
    vcEq (vcJoin (vcJoin u v) w) (vcJoin u (vcJoin v w)) :=
  fun i => natMax_assoc (u i) (v i) (w i)

theorem vcJoin_idem_pt {n : Nat} (v : VClock n) : vcEq (vcJoin v v) v :=
  fun i => natMax_idem (v i)

theorem vcLt_irrefl {n : Nat} (v : VClock n) : ¬ vcLt v v := fun h => by
  cases h.2 with
  | intro i hi => exact Nat.lt_irrefl (v i) hi

theorem vcLt_trans {n : Nat} {u v w : VClock n} (huv : vcLt u v) (hvw : vcLt v w) :
    vcLt u w := by
  refine ⟨vcLe_trans huv.1 hvw.1, ?_⟩
  cases huv.2 with
  | intro i hi => exact ⟨i, Nat.lt_of_lt_of_le hi (hvw.1 i)⟩

theorem vcLt_asymm {n : Nat} {u v : VClock n} (huv : vcLt u v) (hvu : vcLt v u) : False :=
  vcLt_irrefl u (vcLt_trans huv hvu)

theorem vcTick_strict {n : Nat} (self : Fin n) (v : VClock n) :
    vcLt v (vcTick self v) := by
  constructor
  · intro i
    unfold vcTick
    cases natEq i.val self.val with
    | true => exact Nat.le_succ (v i)
    | false => exact Nat.le_refl (v i)
  · refine ⟨self, ?_⟩
    unfold vcTick
    rw [natEq_refl self.val]
    exact Nat.lt_succ_self (v self)

theorem vcReceive_strict_local {n : Nat} (self : Fin n) (localV remoteV : VClock n) :
    vcLt localV (vcReceive self localV remoteV) := by
  have hjoin : vcLe localV (vcJoin localV remoteV) := vcJoin_ge_left localV remoteV
  have htick : vcLt (vcJoin localV remoteV) (vcReceive self localV remoteV) :=
    vcTick_strict self (vcJoin localV remoteV)
  refine ⟨vcLe_trans hjoin htick.1, ?_⟩
  cases htick.2 with
  | intro i hi => exact ⟨i, Nat.lt_of_le_of_lt (hjoin i) hi⟩

theorem vcReceive_strict_remote {n : Nat} (self : Fin n) (localV remoteV : VClock n) :
    vcLt remoteV (vcReceive self localV remoteV) := by
  have hjoin : vcLe remoteV (vcJoin localV remoteV) := vcJoin_ge_right localV remoteV
  have htick : vcLt (vcJoin localV remoteV) (vcReceive self localV remoteV) :=
    vcTick_strict self (vcJoin localV remoteV)
  refine ⟨vcLe_trans hjoin htick.1, ?_⟩
  cases htick.2 with
  | intro i hi => exact ⟨i, Nat.lt_of_le_of_lt (hjoin i) hi⟩

/-- Two-node concurrency witness: independent local ticks on nodes `0` and `1`
    produce causally incomparable vector clocks. -/
theorem concurrent_two_node_witness :
    vcConcurrent
      (vcTick (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) vcZero)
      (vcTick (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ : Fin 2) vcZero) := by
  constructor
  · intro hle
    have h0 := hle ⟨0, Nat.zero_lt_succ 1⟩
    exact Nat.not_succ_le_zero 0 h0
  · intro hle
    have h1 := hle ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    exact Nat.not_succ_le_zero 0 h1

end HummblFormalization.CausalClockExhibit
