import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneRadialArea

/-! The radial integral at time one, in the variable w² = cosh s - cosh r.
The factor two from this substitution is retained. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

/-- Ratio times Gaussian after the Abel substitution in the plane kernel. -/
def integrand (x : ℝ) : ℝ :=
  Real.arcosh x / Real.sinh (Real.arcosh x) * Real.exp (-(Real.arcosh x) ^ 2 / 4)

theorem measurable_integrand : Measurable integrand := by
  unfold integrand Real.arcosh
  fun_prop

theorem integrand_pos {x : ℝ} (hx : 1 < x) : 0 < integrand x :=
  mul_pos (div_pos (Real.arcosh_pos hx) (Real.sinh_pos_iff.mpr (Real.arcosh_pos hx)))
    (Real.exp_pos _)

theorem integrand_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ integrand x :=
  mul_nonneg (div_nonneg (Real.arcosh_nonneg hx)
    (Real.sinh_nonneg_iff.mpr (Real.arcosh_nonneg hx))) (Real.exp_pos _).le

theorem gaussian_bound {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(Real.arcosh x) ^ 2 / 4) ≤ Real.exp 81 * (x ^ 9)⁻¹ := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : x ≤ Real.exp (Real.arcosh x) := by
    rw [Real.exp_arcosh hx]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 9) (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  nlinarith only [sq_nonneg (Real.arcosh x - 18)]

theorem factored_bound {x : ℝ} (hx : 1 ≤ x) (w : ℝ) :
    Real.exp (-(Real.arcosh (x + w ^ 2)) ^ 2 / 4) ≤
      Real.exp 81 * (x ^ 8)⁻¹ * (1 + w ^ 2)⁻¹ := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have h : x ≤ x + w ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  apply (gaussian_bound (hx.trans h)).trans
  rw [mul_assoc, ← mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (Real.exp_pos _).le
  rw [show 9 = 8 + 1 from rfl, pow_succ (x + w ^ 2) 8]
  exact mul_le_mul (pow_le_pow_left₀ hp.le h 8) (add_le_add hx (le_refl (w ^ 2)))
    (by positivity)
    (pow_nonneg (hp.le.trans h) 8)

theorem integrand_bound {x : ℝ} (hx : 1 ≤ x) (w : ℝ) :
    ‖integrand (x + w ^ 2)‖ ≤ Real.exp 81 * (x ^ 8)⁻¹ * (1 + w ^ 2)⁻¹ := by
  have h : 1 ≤ x + w ^ 2 := hx.trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg h)]
  apply le_trans _ (factored_bound hx w)
  unfold integrand
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  have hp := Real.arcosh_nonneg h
  exact div_le_one_of_le₀ (Real.self_le_sinh_iff.mpr hp) (Real.sinh_nonneg_iff.mpr hp)

theorem integrable_integrand {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun w : ℝ => integrand (x + w ^ 2)) (Ioi 0) volume := by
  apply Integrable.mono' (integrable_inv_one_add_sq.integrableOn.const_mul
    (Real.exp 81 * (x ^ 8)⁻¹))
  · exact (measurable_integrand.comp (by fun_prop : Measurable
      (fun w : ℝ => x + w ^ 2))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (integrand_bound hx)

/-- Unnormalized Abel integral for the time-one kernel. -/
def profile (x : ℝ) : ℝ := 2 * ∫ w in Ioi (0 : ℝ), integrand (x + w ^ 2)

theorem measurable_profile : Measurable profile := by
  have h : Measurable (Function.uncurry (fun x w : ℝ => integrand (x + w ^ 2))) :=
    measurable_integrand.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 + p.2 ^ 2))
  exact measurable_const.mul h.stronglyMeasurable.integral_prod_right.measurable

theorem profile_pos {x : ℝ} (hx : 1 ≤ x) : 0 < profile x := by
  refine mul_pos (by norm_num) ((integral_pos_iff_support_of_nonneg
    (fun w => integrand_nonneg (hx.trans (le_add_of_nonneg_right (sq_nonneg w))))
    (integrable_integrand hx)).mpr ?_)
  refine lt_of_lt_of_le (b := (volume.restrict (Ioi (0 : ℝ))) (Ioi 0)) ?_ (measure_mono ?_)
  · simp
  intro w hw
  change 0 < w at hw
  exact (integrand_pos (hx.trans_lt (lt_add_of_pos_right _ (sq_pos_of_pos hw)))).ne'

end WP.V5.Spectral.PlanarCutoffs.TimeOne
