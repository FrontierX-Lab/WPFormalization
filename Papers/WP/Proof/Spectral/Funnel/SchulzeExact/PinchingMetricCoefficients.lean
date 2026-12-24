import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The radial coordinate change for a small hyperbolic cylinder and
uniform coefficient estimates away from its vanishing waist. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

theorem pinching_radial_coordinate_derivative (ell a : ℝ) (hell : 0 < ell) :
    HasDerivAt (fun t : ℝ => Real.arsinh (t / ell)) (1 / Real.sqrt (ell ^ 2 + a ^ 2)) a := by
  have hSquare : ell ^ 2 * (1 + (a / ell) ^ 2) = ell ^ 2 + a ^ 2 := by
    field_simp [hell.ne']
  have hRoot : Real.sqrt (ell ^ 2 + a ^ 2) =
      ell * Real.sqrt (1 + (a / ell) ^ 2) := by
    rw [← hSquare,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hell.le]
  have hD := (Real.hasDerivAt_arsinh (a / ell)).comp a ((hasDerivAt_id a).div_const ell)
  have hEq : (Real.sqrt (1 + (a / ell) ^ 2))⁻¹ * (1 / ell) =
      1 / Real.sqrt (ell ^ 2 + a ^ 2) := by
    rw [hRoot]
    have hNonzero : Real.sqrt (1 + (a / ell) ^ 2) ≠ 0 := by positivity
    field_simp [hNonzero,hell.ne']
  exact hEq ▸ hD

/-- A fixed height bounded away from zero gives a uniform bound on the
reciprocal metric coefficient, of quadratic order in the physical waist. -/
theorem inverse_metric_coefficient_difference_bound (ell a ε : ℝ)
    (hε : 0 < ε) (ha : ε ≤ |a|) :
    |(ell ^ 2 + a ^ 2)⁻¹ - (a ^ 2)⁻¹| ≤ ell ^ 2 / ε ^ 4 := by
  have ha' : 0 < |a| := hε.trans_le ha
  have hNonzero : a ≠ 0 := abs_pos.mp ha'
  have hA : 0 < a ^ 2 := by
    rw [← sq_abs a]
    positivity
  have hD : 0 < ell ^ 2 + a ^ 2 := by positivity
  have hDiff : (a ^ 2)⁻¹ - (ell ^ 2 + a ^ 2)⁻¹ =
      ell ^ 2 / (a ^ 2 * (ell ^ 2 + a ^ 2)) := by
    field_simp [hNonzero,hA.ne',hD.ne'] <;> ring
  rw [abs_sub_comm,hDiff,abs_of_nonneg (by positivity)]
  have hSquare : ε ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ hε.le ha 2
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  calc
    ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
    _ ≤ a ^ 2 * (ell ^ 2 + a ^ 2) :=
      mul_le_mul hSquare (hSquare.trans (le_add_of_nonneg_left (sq_nonneg ell)))
        (sq_nonneg _) hA.le

end WP.V5.Spectral.SchulzeExact
