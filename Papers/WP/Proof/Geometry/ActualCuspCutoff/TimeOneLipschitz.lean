import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneDerivative
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneTransition

/-! The time-one upper half-plane kernel gains a uniform Lipschitz bound
after averaging any measurable function with values in the unit interval. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel

def envelope (r : ℝ) : ℝ := (Real.cosh r ^ 7)⁻¹

theorem envelope_pos (r : ℝ) : 0 < envelope r := by
  unfold envelope
  positivity

theorem envelope_antitone {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) : envelope s ≤ envelope r := by
  unfold envelope
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.cosh_pos _).le ?_ _)
  rw [Real.cosh_le_cosh, abs_of_nonneg hr, abs_of_nonneg (hr.trans hs)]
  exact hs

theorem integrand_lipschitz {r s w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 0 < w) :
    ‖integrand (Real.cosh r + w ^ 2) - integrand (Real.cosh s + w ^ 2)‖ ≤
      2 * Real.exp 81 * (envelope r + envelope s) * (1 + w ^ 2)⁻¹ * ‖r - s‖ := by
  have hm := le_min hr hs
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => integrand (Real.cosh t + w ^ 2))
    (f' := fun t => deriv integrand (Real.cosh t + w ^ 2) * Real.sinh t)
    (fun t ht => (integrand_radial_derivative (hm.trans (mem_Ici.mp ht)) hw).1.hasDerivWithinAt)
    ?_ (convex_Ici (min r s)) (mem_Ici.mpr (min_le_right r s)) (mem_Ici.mpr (min_le_left r s))
  intro t ht
  apply (integrand_radial_derivative (hm.trans ht) hw).2.trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  apply (envelope_antitone hm ht).trans
  rcases le_total r s with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (envelope_pos _).le
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (envelope_pos _).le

theorem profile_lipschitz {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖profile (Real.cosh r) - profile (Real.cosh s)‖ ≤
      2 * weightConstant * (envelope r + envelope s) * ‖r - s‖ := by
  unfold profile
  rw [← mul_sub, ← integral_sub (integrable_integrand (Real.one_le_cosh r))
    (integrable_integrand (Real.one_le_cosh s)), norm_mul, Real.norm_of_nonneg
      (show (0 : ℝ) ≤ 2 by norm_num)]
  let c := 2 * Real.exp 81 * (envelope r + envelope s) * ‖r - s‖
  have h : ‖∫ w in Ioi (0 : ℝ),
      integrand (Real.cosh r + w ^ 2) - integrand (Real.cosh s + w ^ 2)‖ ≤
      ∫ w in Ioi (0 : ℝ), c * (1 + w ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.integrableOn.const_mul c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (integrand_lipschitz hr hs hw).trans_eq (by unfold c; ring)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  rw [integral_const_mul]
  unfold weightConstant c
  ring

theorem envelope_integral (p : ℍ) :
    (∫ w : ℍ, envelope (dist w p)) = ∫ w : ℍ, envelope (dist w UpperHalfPlane.I) := by
  let f := fun t : ℝ => (t ^ 7)⁻¹
  have he (z : ℍ) : (∫ w : ℍ, envelope (dist w z)) =
      ∫ x, f x ∂(ENNReal.ofReal (2 * π) • (volume.restrict (Ici (1 : ℝ)))) := by
    have hm : Measurable f := by unfold f; fun_prop
    rw [← area_coordinate z, integral_map (by fun_prop) hm.aestronglyMeasurable]
    rfl
  exact (he p).trans (he UpperHalfPlane.I).symm

end WP.V5.Spectral.PlanarCutoffs.TimeOne
