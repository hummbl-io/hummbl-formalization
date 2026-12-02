import Init

/-!
# Critical Line Lab — a finite exhibit model

One term represents an entire conjugate-pair contribution. Its value at each
sample is fixed before playback. The endpoint sums a finite list using an
associative, commutative operation. The replay records the sums of its prefixes.
This module concerns the exact model. It makes no claim about zeta zeros,
convergence of an infinite series, floating-point arithmetic, or Gyre's code.
-/

namespace HummblFormalization.CriticalLineExhibit

variable {Term Sample Value : Type}

/-- The endpoint at one sample, including the baseline exactly once. -/
def endpoint (add : Value → Value → Value) (baseline : Value)
    (valueAt : Term → Sample → Value) (x : Sample) : List Term → Value
  | [] => baseline
  | t :: ts => add (valueAt t x) (endpoint add baseline valueAt x ts)

/-- Reorder the same finite contributions, retaining their multiplicities. -/
theorem endpoint_perm (add : Value → Value → Value) (baseline : Value)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (comm : ∀ a b, add a b = add b a)
    (valueAt : Term → Sample → Value) (x : Sample) {xs ys : List Term}
    (h : xs.Perm ys) : endpoint add baseline valueAt x xs = endpoint add baseline valueAt x ys := by
  have exchange (a b c : Value) : add a (add b c) = add b (add a c) :=
    (assoc a b c).symm.trans ((congrArg (fun v => add v c) (comm a b)).trans (assoc b a c))
  induction h with
  | nil => rfl
  | cons t _ ih => exact congrArg (add (valueAt t x)) ih
  | swap _ _ _ => exact exchange _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Frames 0 through N, evaluated at one sample of the same baseline. -/
def replay (add : Value → Value → Value) (baseline : Value)
    (valueAt : Term → Sample → Value) (x : Sample) (order : List Term) : List Value :=
  (List.range (order.length + 1)).map fun k => endpoint add baseline valueAt x (order.take k)

/-- Integer-valued constant contributions give an exact, inspectable witness. -/
def literal (n : Int) (_ : Unit) : Int := n

theorem permuted_replays_differ :
    ([3, -1] : List Int).Perm [-1, 3] ∧
    endpoint (· + ·) 0 literal () [3, -1] = endpoint (· + ·) 0 literal () [-1, 3] ∧
    replay (· + ·) 0 literal () [3, -1] = [0, 3, 2] ∧
    replay (· + ·) 0 literal () [-1, 3] = [0, -1, 2] :=
  ⟨List.Perm.swap (-1 : Int) 3 [], rfl, rfl, rfl⟩

end HummblFormalization.CriticalLineExhibit
