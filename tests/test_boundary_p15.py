"""Which premise must every sufficient subset contain? Test examples stay outside the admission ledger."""

from boundary_lean import BoundaryProofs

PROBES = """
namespace BoundaryP15

open HummblFormalization.Base120.Semantics.P15
open HummblFormalization.Logic

-- Inclusion here is by formula. Order and multiplicity do not matter.
example {Γ : List Formula} {a φ : Formula} :
    LoadBearing Γ a φ ↔
      Derivation Γ φ ∧
      ∀ Δ : List Formula, (∀ ψ, ψ ∈ Δ → ψ ∈ Γ) →
        Derivation Δ φ → a ∈ Δ := by
  constructor
  · rintro ⟨hd, hnot⟩
    refine ⟨hd, ?_⟩
    intro Δ hsub hΔ
    by_cases ha : a ∈ Δ
    · exact ha
    · apply False.elim
      apply hnot
      apply weakening hΔ
      intro ψ hψ
      have hne : ψ ≠ a := by
        intro he
        subst ψ
        exact ha hψ
      exact List.mem_filter.mpr ⟨hsub ψ hψ, decide_eq_true hne⟩
  · rintro ⟨hd, hall⟩
    refine ⟨hd, ?_⟩
    intro hΔ
    have hsub : ∀ ψ, ψ ∈ without Γ a → ψ ∈ Γ := by
      intro ψ hψ
      exact (List.mem_filter.mp hψ).1
    have ha := hall (without Γ a) hsub hΔ
    simp [without] at ha

-- Distinct Boolean-certified formulas require distinct witnesses.
example {Γ : List Formula} {a b φ : Formula} {v : Valuation}
    (hd : Derivation Γ φ) (hφ : eval v φ = false)
    (ha : Satisfies v (without Γ a))
    (hb : Satisfies v (without Γ b)) :
    a = b := by
  by_cases hab : a = b
  · exact hab
  · have hv : Satisfies v Γ := by
      intro ψ hψ
      by_cases he : ψ = a
      · subst ψ
        exact hb a (List.mem_filter.mpr ⟨hψ, decide_eq_true hab⟩)
      · exact ha ψ (List.mem_filter.mpr ⟨hψ, decide_eq_true he⟩)
    exact False.elim (not_derivable_of_countermodel hv hφ hd)

-- False premise, true goal. This valuation cannot certify necessity.
example :
    LoadBearing [.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0) (.atom 1) ∧
    ∃ v : Valuation,
      Satisfies v (without [.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0)) ∧
      eval v (.atom 0) = false ∧ eval v (.atom 1) = true := by
  refine ⟨example_loadBearing, fun n => decide (n = 1), ?_, rfl, rfl⟩
  have hw : without [.atom 0, .imp (.atom 0) (.atom 1)] (.atom 0) =
      [.imp (.atom 0) (.atom 1)] := by decide
  rw [hw]
  intro ψ hψ
  rw [List.mem_singleton] at hψ
  subst ψ
  rfl

example (a : Formula) : without [a, a] a = [] := by
  simp [without]

end BoundaryP15
"""


class P15Boundaries(BoundaryProofs):
    model = "P15"
    dependencies = (
        "Logic",
        "Logic/PeirceUnderivable",
        "Logic/MinimalLogic",
    )

    def test_live_proofs(self):
        self.check_lean(PROBES)
