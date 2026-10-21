import Physlib.Units.WithDim.Basic
import HummblFormalization.Physics.Kinematics

/-!
# Kinematics dimensional consistency with WithDim (HUMMBL × Physlib)

Following the exact pattern from `physlib-Units-Examples.lean`
(`EnergyMassWithDim'` / `energyMassWithDim'_isDimensionallyCorrect`),
we define dimension-carrying statements for fundamental kinematics
relations using `WithDim` and prove each is `IsDimensionallyCorrect`.

No `sorry`, `axiom`, `partial`, or `unsafe`.
-/

namespace HummblFormalization.Physics.KinematicsWithDim

open Dimension
open CarriesDimension
open LTMCTUnitChoices
open UnitDependent
open HasDim
open WithDim

/-!
## (1) Displacement s = v·t
-/

/-- s = v·t, where s,v,t carry their canonical dimensions via WithDim.
  The cast accounts for the normalisation `(L𝓭 * T𝓭⁻¹) * T𝓭 → L𝓭`. -/
def displacement_eq_vel_mul_time
    (s : WithDim L𝓭 ℝ)
    (v : WithDim (L𝓭 * T𝓭⁻¹) ℝ)
    (t : WithDim T𝓭 ℝ) : Prop :=
  s = cast (v * t)

lemma displacement_eq_vel_mul_time_isDimensionallyCorrect :
    IsDimensionallyCorrect displacement_eq_vel_mul_time := by
  simp [funext_iff, displacement_eq_vel_mul_time]

/-!
## (2) Momentum p = m·v
-/

/-- p = m·v, where p,m,v carry their canonical dimensions via WithDim.
  The cast accounts for the normalisation `M𝓭 * (L𝓭 * T𝓭⁻¹) → M𝓭 * L𝓭 * T𝓭⁻¹`. -/
def momentum_eq_mass_mul_vel
    (p : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹) ℝ)
    (m : WithDim M𝓭 ℝ)
    (v : WithDim (L𝓭 * T𝓭⁻¹) ℝ) : Prop :=
  p = cast (m * v)

lemma momentum_eq_mass_mul_vel_isDimensionallyCorrect :
    IsDimensionallyCorrect momentum_eq_mass_mul_vel := by
  simp [funext_iff, momentum_eq_mass_mul_vel]

end HummblFormalization.Physics.KinematicsWithDim
