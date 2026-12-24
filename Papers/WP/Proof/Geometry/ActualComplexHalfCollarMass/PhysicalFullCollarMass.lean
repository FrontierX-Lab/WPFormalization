import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.PhysicalHalfCollarMass

/-! BOTH physical half-collars retain their actual endpoint means. Radial
reflection changes the actual differential sign but not its energy; the
whole original interval and all angular modes are kept. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem reflected_C1_coordinate_derivatives (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) (p : Plane) :
    fderiv ℝ (v ∘ radialReflection) p (1, 0) = -fderiv ℝ v (radialReflection p) (1, 0) ∧
    fderiv ℝ (v ∘ radialReflection) p (0, 1) = fderiv ℝ v (radialReflection p) (0, 1) := by
  have hc := fderiv_comp p ((hv.differentiable (by norm_num)) (radialReflection p))
    ((radialReflection_contDiff.differentiable (by norm_num)) p)
  constructor
  · rw [hc, ContinuousLinearMap.comp_apply, radialReflection_fderiv]
    have hvec : ((-(1 : ℝ), (0 : ℝ)) : Plane) = -(1, 0) := by simp
    change fderiv ℝ v (radialReflection p) (-1, 0) = _
    rw [hvec]
    exact map_neg _ _
  · rw [hc, ContinuousLinearMap.comp_apply, radialReflection_fderiv]
    simp only [neg_zero]

theorem physical_full_C1_mass_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    (∫ r in (-R)..R, ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2)) ≤
      2 * ell * Real.sinh R *
        (‖actualRadialCoefficient v 0 R‖ ^ 2 + ‖actualRadialCoefficient v 0 (-R)‖ ^ 2) +
        8 * (∫ r in (-R)..R, ell * Real.cosh r *
          (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) +
        ((ell * Real.cosh R) ^ 2 / (2 * Real.pi) ^ 2) *
          ∫ r in (-R)..R, (ell * Real.cosh r)⁻¹ *
            (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) := by
  have hp := physical_half_C1_mass_bound ell R hell hR v hv hperiod
  have hn := physical_half_C1_mass_bound ell R hell hR (v ∘ radialReflection)
    (hv.comp radialReflection_contDiff) (fun r => hperiod (-r))
  have hdx (p : Plane) := (reflected_C1_coordinate_derivatives v hv p).1
  have hdy (p : Plane) := (reflected_C1_coordinate_derivatives v hv p).2
  simp_rw [hdx, hdy, norm_neg] at hn
  have hmean : actualRadialCoefficient (v ∘ radialReflection) 0 R =
      actualRadialCoefficient v 0 (-R) := rfl
  rw [hmean] at hn
  simp only [Function.comp_apply, radialReflection] at hn
  have hmNeg : (∫ r in 0..R, ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖v (-r, theta)‖ ^ 2)) =
      ∫ r in (-R)..0, ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2) := by
    simpa only [Real.cosh_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun r => ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2)) (a := 0) (b := R))
  have hrNeg : (∫ r in 0..R, ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (-r, theta) (1, 0)‖ ^ 2)) =
      ∫ r in (-R)..0, ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2) := by
    simpa only [Real.cosh_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun r => ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) (a := 0) (b := R))
  have htNeg : (∫ r in 0..R, (ell * Real.cosh r)⁻¹ *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (-r, theta) (0, 1)‖ ^ 2)) =
      ∫ r in (-R)..0, (ell * Real.cosh r)⁻¹ *
        (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) := by
    simpa only [Real.cosh_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun r => (ell * Real.cosh r)⁻¹ *
        (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2)) (a := 0) (b := R))
  rw [hmNeg, hrNeg, htNeg] at hn
  have hw : Continuous (fun r => ell * Real.cosh r) := continuous_const.mul Real.continuous_cosh
  have hwi : Continuous (fun r => (ell * Real.cosh r)⁻¹) :=
    hw.inv₀ fun r => (mul_pos hell (Real.cosh_pos r)).ne'
  have hm : Continuous (fun r => ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2)) :=
    hw.mul (continuous_circle_interval_integral _ (hv.continuous.norm.pow 2))
  have hr : Continuous (fun r => ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) :=
    hw.mul (continuous_circle_interval_integral _
      (((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2))
  have ht : Continuous (fun r => (ell * Real.cosh r)⁻¹ *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2)) :=
    hwi.mul (continuous_circle_interval_integral _
      (((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2))
  have hmSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hm.intervalIntegrable (-R) 0) (hm.intervalIntegrable 0 R)
  have hrSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hr.intervalIntegrable (-R) 0) (hr.intervalIntegrable 0 R)
  have htSplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ht.intervalIntegrable (-R) 0) (ht.intervalIntegrable 0 R)
  rw [← hmSplit, ← hrSplit, ← htSplit]
  nlinarith

end WP.V5.Stage1.FermiCollar
