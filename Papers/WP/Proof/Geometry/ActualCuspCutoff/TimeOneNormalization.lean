import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneGaussian
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneAbel
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneTransition

/-! Exact normalization of the Abel kernel in the hyperbolic plane. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

theorem coordinate_integral (w : ℝ) :
    (∫ x in Ioi (1 : ℝ), integrand (x + w ^ 2)) =
      2 * Real.exp (-(Real.arcosh (1 + w ^ 2)) ^ 2 / 4) := by
  let a := Real.arcosh (1 + w ^ 2)
  let f := fun t => Real.cosh t - w ^ 2
  have ha : 1 ≤ 1 + w ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hc : 0 ≤ a := Real.arcosh_nonneg ha
  have hi : f '' Ioi a = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      change a < t at ht
      have hh : Real.cosh a < Real.cosh t := by
        rw [Real.cosh_lt_cosh,abs_of_nonneg hc,abs_of_nonneg (hc.trans ht.le)]
        exact ht
      rw [show Real.cosh a = 1 + w ^ 2 from Real.cosh_arcosh ha] at hh
      exact lt_sub_iff_add_lt.mpr hh
    · intro hx
      change 1 < x at hx
      have h := add_lt_add_left hx (w ^ 2)
      have hx' : 1 < x + w ^ 2 := ha.trans_lt h
      refine ⟨Real.arcosh (x + w ^ 2),
        (Real.arcosh_lt_arcosh (zero_lt_one.trans_le ha) (zero_lt_one.trans hx')).mpr h,?_⟩
      unfold f
      rw [Real.cosh_arcosh hx'.le,add_sub_cancel_right]
  have hm : MonotoneOn f (Ioi a) := by
    intro x hx y hy h
    refine sub_le_sub ?_ le_rfl
    rw [Real.cosh_le_cosh, abs_of_nonneg (hc.trans (le_of_lt hx)),
      abs_of_nonneg (hc.trans (le_of_lt hy))]
    exact h
  have hd (t : ℝ) (_ : t ∈ Ioi a) : HasDerivWithinAt f (Real.sinh t) (Ioi a) t :=
    ((Real.hasDerivAt_cosh t).sub_const _).hasDerivWithinAt
  rw [← hi, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm,
    ← gaussian_tail]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have hp := hc.trans_lt (mem_Ioi.mp ht)
  have hs := Real.sinh_pos_iff.mpr hp
  dsimp only [f, integrand]
  rw [sub_add_cancel,Real.arcosh_cosh hp.le,smul_eq_mul]
  field_simp

theorem profile_integral :
    (∫ x in Ioi (1 : ℝ), profile x) = 2 * Real.sqrt 2 * Real.exp (1 / 4) * Real.sqrt π := by
  let h := fun x w : ℝ => integrand (x + w ^ 2)
  have hm : Measurable (Function.uncurry h) :=
    measurable_integrand.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 + p.2 ^ 2))
  have hi : Integrable (Function.uncurry h)
      ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioi 0))) := by
    have hu : IntegrableOn (fun x : ℝ => (x ^ 8)⁻¹) (Ioi 1) volume :=
      (power_tail 8 (by decide)).mono_set Ioi_subset_Ici_self
    refine ((hu.const_mul (Real.exp 81)).mul_prod
      integrable_inv_one_add_sq.integrableOn).mono' hm.aestronglyMeasurable ?_
    have hf : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (1 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ))), p.1 ∈ Ioi (1 : ℝ) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [hf] with p hp
    exact integrand_bound (le_of_lt hp) _
  change (∫ x in Ioi (1 : ℝ), 2 * ∫ w in Ioi (0 : ℝ), h x w) = _
  rw [integral_const_mul, integral_integral_swap hi]
  unfold h
  simp_rw [coordinate_integral]
  rw [integral_const_mul, gaussian_height]
  ring

theorem exact_mass : mass = 4 * π * Real.sqrt 2 * Real.exp (1 / 4) * Real.sqrt π := by
  have hh : mass = ∫ x, profile x ∂(Measure.map
      (fun q : ℍ => Real.cosh (dist q UpperHalfPlane.I)) volume) := by
    rw [integral_map (by fun_prop) measurable_profile.aestronglyMeasurable]
    rfl
  rw [hh, area_coordinate, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_Ici_eq_integral_Ioi, profile_integral]
  ring

/-- Time-one kernel in the geodesic distance variable, with the
factor √2 exp(-1/4) / (4π)^(3/2). -/
theorem kernel_formula (p q : ℍ) :
    kernel p q = Real.sqrt 2 * Real.exp (-1 / 4) / (4 * π * Real.sqrt (4 * π)) *
      ∫ s in Ioi (dist q p), s * Real.exp (-s ^ 2 / 4) /
        Real.sqrt (Real.cosh s - Real.cosh (dist q p)) := by
  rw [kernel,profile_abel dist_nonneg,exact_mass]
  congr 1
  rw [show (-1 : ℝ) / 4 = -(1 / 4) by ring,Real.exp_neg,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end WP.V5.Spectral.PlanarCutoffs.TimeOne
