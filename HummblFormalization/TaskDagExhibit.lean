import Init

/-!
# Task DAG exhibit — acyclic dependencies, topological ordering, and prefix-closed schedules

Formalization exhibit for HUMMBL multi-agent workflow orchestration and DAG
scheduling (`MISSION.md`: "governance *when stated as theorems*"). Models a
directed acyclic task dependency graph (`TaskDag`) via a strictly increasing
topological level function (`dep u v → level u < level v`), transitive
prerequisite chains (`Prereq`), finite execution schedules (`Schedule := List
Nat`), topological schedule validity (`ValidSchedule`), and level-sorted
schedules (`LevelNonDecreasing`).

## Main results

1. **Strict prerequisite acyclicity**: every transitive prerequisite chain
   `Prereq g u v` strictly increases topological level (`prereq_level_lt`),
   ruling out self-dependencies (`no_circular_dependency`), mutual dependency
   cycles (`no_mutual_deadlock`), and general three-task cycles
   (`no_three_cycle`).
2. **Topological schedule ordering**: in a `ValidSchedule g sched`, whenever
   both a prerequisite `u` and dependent `v` appear in `sched` (`u` at index `i`,
   `v` at index `j`), `u` executes strictly earlier (`i < j`). Note that
   `ValidSchedule` constrains ordering only among tasks included in `sched` and
   does not require omitted prerequisites to appear or have completed. Empty and
   singleton schedules are valid (`validSchedule_nil`, `validSchedule_singleton`);
   every prefix and tail of a valid schedule is valid (`validSchedule_prefix`,
   `validSchedule_cons_tail`).
3. **Level-ordered scheduling soundness**: any schedule sorted in non-decreasing
   topological level order (`LevelNonDecreasing g sched`) satisfies
   `ValidSchedule` (`levelNonDecreasing_is_validSchedule`), guaranteeing that no
   included task precedes any included prerequisite. Safe dispatch additionally
   requires all prerequisites outside the schedule to have completed.
4. **Parallel batch (antichain) independence**: any two tasks at the same
   topological level (`g.level u = g.level v`) have neither `Prereq g u v` nor
   `Prereq g v u` (`same_level_independent`), and any all-same-level batch
   satisfies `ValidSchedule` in any order (`same_level_batch_valid`). These
   results prove internal dependency independence within a level wave, not
   dispatch readiness: safe parallel dispatch also requires all prerequisites
   outside the batch to have completed.

## What this is NOT

* Not a dynamic Kahn/DFS cycle-finding implementation over adjacency matrices
  or a distributed worker queue.
* Not a completeness or readiness proof for partial schedules: `ValidSchedule`
  checks ordering only among included tasks and does not require omitted
  prerequisites to appear or have completed.
* Not a claim that any sibling workflow runner compiles from this Lean model.
* Init-only (no Mathlib). No `sorry`, `axiom`, `partial`, `unsafe`, or
  `native_decide`.
-/

namespace HummblFormalization.TaskDagExhibit

-------------------------------------------------------------------------------
-- 1. Layered task DAG & transitive prerequisites
-------------------------------------------------------------------------------

/-- Directed acyclic task graph witnessed by a strictly level-increasing map. -/
structure TaskDag where
  level : Nat → Nat
  dep : Nat → Nat → Prop
  level_increasing : ∀ u v, dep u v → level u < level v

/-- Transitive prerequisite relation: `u` must complete before `v`. -/
inductive Prereq (g : TaskDag) : Nat → Nat → Prop where
  | direct {u v : Nat} : g.dep u v → Prereq g u v
  | trans {u v w : Nat} : Prereq g u v → Prereq g v w → Prereq g u w

theorem prereq_level_lt (g : TaskDag) {u v : Nat} (h : Prereq g u v) :
    g.level u < g.level v := by
  induction h with
  | direct hd => exact g.level_increasing _ _ hd
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem no_circular_dependency (g : TaskDag) (u : Nat) : ¬ Prereq g u u := fun h =>
  Nat.lt_irrefl (g.level u) (prereq_level_lt g h)

theorem no_mutual_deadlock (g : TaskDag) {u v : Nat}
    (huv : Prereq g u v) (hvu : Prereq g v u) : False :=
  no_circular_dependency g u (Prereq.trans huv hvu)

theorem no_three_cycle (g : TaskDag) {u v w : Nat}
    (huv : Prereq g u v) (hvw : Prereq g v w) (hwu : Prereq g w u) : False :=
  no_circular_dependency g u (Prereq.trans (Prereq.trans huv hvw) hwu)

/-- Wave parallelism safety: two tasks sharing the same topological level have
    no prerequisite dependency in either direction. -/
theorem same_level_independent (g : TaskDag) {u v : Nat} (heq : g.level u = g.level v) :
    ¬ Prereq g u v ∧ ¬ Prereq g v u := by
  constructor
  · intro huv
    have hlt : g.level u < g.level v := prereq_level_lt g huv
    rw [heq] at hlt
    exact Nat.lt_irrefl (g.level v) hlt
  · intro hvu
    have hlt : g.level v < g.level u := prereq_level_lt g hvu
    rw [heq] at hlt
    exact Nat.lt_irrefl (g.level v) hlt

-------------------------------------------------------------------------------
-- 2. Finite schedules, topological validity, and level-sorted soundness
-------------------------------------------------------------------------------

/-- Finite execution schedule represented as an ordered list of task IDs. -/
abbrev Schedule := List Nat

/-- Indexed task lookup at 0-based position `i`. -/
def taskAt : Schedule → Nat → Option Nat
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: rest, i + 1 => taskAt rest i

/-- A schedule is topologically valid if no included task is scheduled before any
    of its included prerequisites (`i ≤ j` with `u` at `i` and `v` at `j` implies
    `¬ Prereq g v u`). This constrains ordering only among tasks included in
    `sched` and does not require omitted prerequisites to appear or complete. -/
def ValidSchedule (g : TaskDag) (sched : Schedule) : Prop :=
  ∀ i j u v, i ≤ j → taskAt sched i = some u → taskAt sched j = some v → ¬ Prereq g v u

/-- A schedule is level-sorted if its task levels are monotonically non-decreasing. -/
def LevelNonDecreasing (g : TaskDag) (sched : Schedule) : Prop :=
  ∀ i j u v, i ≤ j → taskAt sched i = some u → taskAt sched j = some v →
    g.level u ≤ g.level v

theorem validSchedule_nil (g : TaskDag) : ValidSchedule g [] := fun _ _ _ _ _ h => by
  cases h

theorem validSchedule_singleton (g : TaskDag) (t : Nat) : ValidSchedule g [t] := by
  intro i j u v _ hi hj
  cases i with
  | zero =>
    cases j with
    | zero =>
      have hu : t = u := Option.some.inj hi
      have hv : t = v := Option.some.inj hj
      rw [← hu, ← hv]
      exact no_circular_dependency g t
    | succ j' => cases hj
  | succ i' => cases hi

theorem validSchedule_cons_tail (g : TaskDag) (hd : Nat) (tl : Schedule)
    (hval : ValidSchedule g (hd :: tl)) : ValidSchedule g tl := by
  intro i j u v hle hi hj
  exact hval (i + 1) (j + 1) u v (Nat.succ_le_succ hle) hi hj

private theorem taskAt_append_left {s₁ s₂ : Schedule} {i u : Nat}
    (h : taskAt s₁ i = some u) : taskAt (s₁ ++ s₂) i = some u := by
  induction s₁ generalizing i with
  | nil => cases h
  | cons hd tl ih =>
    cases i with
    | zero => exact h
    | succ i' => exact ih h

/-- Every prefix `s₁` of a valid concatenated schedule `s₁ ++ s₂` is valid. -/
theorem validSchedule_prefix (g : TaskDag) (s₁ s₂ : Schedule)
    (hval : ValidSchedule g (s₁ ++ s₂)) : ValidSchedule g s₁ := by
  intro i j u v hle hi hj
  exact hval i j u v hle (taskAt_append_left hi) (taskAt_append_left hj)

/-- If a prerequisite `u` and dependent `v` both appear in a valid schedule,
    `u` must execute strictly earlier than `v`. -/
theorem validSchedule_prereq_strictly_earlier (g : TaskDag) (sched : Schedule)
    (hval : ValidSchedule g sched) {i j u v : Nat}
    (hi : taskAt sched i = some u) (hj : taskAt sched j = some v)
    (hpre : Prereq g u v) : i < j := by
  cases hcmp : Nat.decLe j i with
  | isTrue hji => exact False.elim (hval j i v u hji hj hi hpre)
  | isFalse hnot => exact Nat.gt_of_not_le hnot

/-- Level-sorted soundness: any schedule ordered in non-decreasing topological
    level order is guaranteed to be a topologically valid schedule. -/
theorem levelNonDecreasing_is_validSchedule (g : TaskDag) (sched : Schedule)
    (hnd : LevelNonDecreasing g sched) : ValidSchedule g sched := by
  intro i j u v hle hi hj hpre
  have hlev_le : g.level u ≤ g.level v := hnd i j u v hle hi hj
  have hlev_lt : g.level v < g.level u := prereq_level_lt g hpre
  exact Nat.lt_irrefl (g.level v) (Nat.lt_of_lt_of_le hlev_lt hlev_le)

/-- Prepending a task whose level does not exceed any task in a level-sorted
    schedule yields a level-sorted (and therefore valid) schedule. -/
theorem levelNonDecreasing_cons (g : TaskDag) (hd : Nat) (tl : Schedule)
    (hmin : ∀ j v, taskAt tl j = some v → g.level hd ≤ g.level v)
    (htl : LevelNonDecreasing g tl) :
    LevelNonDecreasing g (hd :: tl) := by
  intro i j u v hle hi hj
  cases i with
  | zero =>
    have hu : hd = u := Option.some.inj hi
    rw [← hu]
    cases j with
    | zero =>
      have hv : hd = v := Option.some.inj hj
      rw [← hv]
      exact Nat.le_refl (g.level hd)
    | succ j' => exact hmin j' v hj
  | succ i' =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero i' hle)
    | succ j' => exact htl i' j' u v (Nat.le_of_succ_le_succ hle) hi hj

/-- All-same-level wave batch: any schedule whose tasks all share the same
    level `k` is level-sorted and hence satisfies `ValidSchedule` in any
    execution order (internal dependency independence only; safe dispatch
    additionally requires all prerequisites outside the batch to have completed). -/
theorem same_level_batch_valid (g : TaskDag) (sched : Schedule) (k : Nat)
    (hsame : ∀ i u, taskAt sched i = some u → g.level u = k) :
    ValidSchedule g sched := by
  apply levelNonDecreasing_is_validSchedule
  intro i j u v _ hi hj
  rw [hsame i u hi, hsame j v hj]
  exact Nat.le_refl k

end HummblFormalization.TaskDagExhibit
