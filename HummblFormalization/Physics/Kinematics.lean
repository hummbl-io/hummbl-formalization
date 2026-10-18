import Physlib.Units.LTMCTDimensionBase
import HummblFormalization.Physics.Dimensional

/-!
# Kinematics dimensional consistency proofs (HUMMBL × Physlib)

Proves fundamental kinematics relations are dimensionally consistent
at the Dimension level, using Physlib's `LTMCTDimensionBase` generators
`L𝓭`, `T𝓭`, `M𝓭` and the `ac_rfl` tactic.

No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Physics.Kinematics

open HummblFormalization.Physics
open Dimension

/-- Displacement (length). -/
def displacement : Dimension LTMCTDimensionBase := L𝓭

/-- Momentum: mass times velocity. -/
def momentum : Dimension LTMCTDimensionBase := M𝓭 * velocity

/-- Impulse: force times time. -/
def impulse : Dimension LTMCTDimensionBase := force * T𝓭

/-!
## Part 1: Positive dimensional consistency proofs
-/

/-- Displacement s = v·t is dimensionally consistent.
  `velocity * T𝓭` = `(L𝓭 * T𝓭⁻¹) * T𝓭` = `L𝓭` = `displacement`. -/
theorem displacement_eq_vel_mul_time :
    displacement = velocity * T𝓭 := by
  simp [displacement, velocity]

/-- Displacement s = ½·a·t² is dimensionally consistent (the ½ is dimensionless).
  `acceleration * T𝓭 * T𝓭` = `(velocity * T𝓭⁻¹) * T𝓭 * T𝓭` = `L𝓭` = `displacement`. -/
theorem displacement_eq_half_accel_mul_time_sq :
    displacement = acceleration * T𝓭 * T𝓭 := by
  simp [displacement, acceleration, velocity]

/-- v² = 2·a·s is dimensionally consistent (the 2 is dimensionless).
  `(velocity)²` = `(L𝓭 * T𝓭⁻¹)²` = `acceleration * L𝓭` = `(L𝓭 * T𝓭⁻²) * L𝓭`.
  Both reduce to `L𝓭² * T𝓭⁻²`. -/
theorem vel_sq_eq_two_accel_mul_displacement :
    velocity * velocity = acceleration * displacement := by
  simp [velocity, acceleration, displacement]
  ac_rfl

/-- Impulse (F·t) equals change in momentum (Δp).
  `force * T𝓭` = `(M𝓭 * acceleration) * T𝓭` = `M𝓭 * L𝓭 * T𝓭⁻¹` = `momentum`. -/
theorem impulse_eq_momentum_change :
    impulse = momentum := by
  simp [impulse, force, acceleration, velocity, momentum]
  ac_rfl

/-!
## Part 2: Negative proof — s ≠ v·t²
-/

/-- s = v·t² is NOT dimensionally consistent.
  `displacement` has time-exponent 0,
  `velocity * T𝓭 * T𝓭` has time-exponent 1,
  so they differ on the `time` exponent projection. -/
theorem displacement_ne_vel_mul_time_sq :
    displacement ≠ velocity * T𝓭 * T𝓭 := by
  intro h
  have ht := congrArg Dimension.time h
  simp [displacement, velocity, T𝓭] at ht

end HummblFormalization.Physics.Kinematics
