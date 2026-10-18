import Physlib.Units.LTMCTDimensionBase

/-!
# Dimensional soundness exhibit (HUMMBL × Physlib)

HUMMBL's first use of Physlib (`leanprover-community/physlib`, tag `v4.34.1`).

Derived dimensions are built from Physlib's default base `LTMCTDimensionBase`
(length, time, mass, charge, temperature) and its generators `L𝓭`, `T𝓭`, `M𝓭`.
The identities below are machine-checked statements of dimensional consistency.
They are the kind of claim a numeric units checker (for example Python `pint`)
can only sample, while here they hold for the whole dimension group.

No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Physics

open Dimension

/-- Velocity: length per time. -/
def velocity : Dimension LTMCTDimensionBase := L𝓭 * T𝓭⁻¹

/-- Acceleration: velocity per time. -/
def acceleration : Dimension LTMCTDimensionBase := velocity * T𝓭⁻¹

/-- Force: mass times acceleration (Newton's second law). -/
def force : Dimension LTMCTDimensionBase := M𝓭 * acceleration

/-- Energy: mass times length squared per time squared. -/
def energy : Dimension LTMCTDimensionBase := M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹

/-- Power: energy per time. -/
def power : Dimension LTMCTDimensionBase := energy * T𝓭⁻¹

/-- Work (force × distance) has the dimension of energy. -/
theorem work_is_energy : force * L𝓭 = energy := by
  simp only [force, acceleration, velocity, energy]
  ac_rfl

/-- Kinetic energy `½ m v²` has the dimension of energy (the `½` is dimensionless). -/
theorem kinetic_energy_is_energy : M𝓭 * velocity * velocity = energy := by
  simp only [velocity, energy]
  ac_rfl

/-- Mass–energy equivalence `E = m c²` is dimensionally consistent. -/
theorem mass_energy_is_energy : M𝓭 * (L𝓭 * T𝓭⁻¹) * (L𝓭 * T𝓭⁻¹) = energy := by
  simp only [energy]
  ac_rfl

/-- Power × time is energy. -/
theorem power_mul_time_is_energy : power * T𝓭 = energy := by
  simp [power]

/-- Velocity and energy are different dimensions: they disagree on the mass exponent. -/
theorem velocity_ne_energy : velocity ≠ energy := by
  intro h
  have hm := congrArg Dimension.mass h
  simp [velocity, energy, M𝓭] at hm

end HummblFormalization.Physics
