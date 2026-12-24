import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualRadialMeanMass

/-! The original period-one C1 Fermi half-collar has the paper's actual
radial/angular metric weights. Its mass bound keeps the exact outer mean,
coefficient two, radial coefficient eight, and full nonzero angular energy. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

theorem physical_half_C1_mass_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    (∫ r in 0..R, ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2)) ≤
      2 * ell * Real.sinh R * ‖actualRadialCoefficient v 0 R‖ ^ 2 +
        8 * (∫ r in 0..R, ell * Real.cosh r *
          (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) +
        ((ell * Real.cosh R) ^ 2 / (2 * Real.pi) ^ 2) *
          ∫ r in 0..R, (ell * Real.cosh r)⁻¹ *
            (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) := by
  let C := (2 * Real.pi) ^ 2
  let B := ell * Real.cosh R
  let w := fun r : ℝ => ell * Real.cosh r
  let A := fun r : ℝ => ∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2
  have hC : 0 < C := sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)
  have hw (r : ℝ) : 0 < w r := mul_pos hell (Real.cosh_pos r)
  have hA (r : ℝ) : 0 ≤ A r := intervalIntegral.integral_nonneg (by norm_num)
    (fun theta _ => sq_nonneg _)
  have hzero (r : ℝ) : actualRadialCoefficient v 0 r = ∫ theta in (0 : ℝ)..1, v (r, theta) := by
    simp [actualRadialCoefficient, actualCircleCoefficient, circleMode]
  have hpoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) :
      w r * (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2) ≤
        w r * ‖actualRadialCoefficient v 0 r‖ ^ 2 + (B ^ 2 / C) * ((w r)⁻¹ * A r) := by
    have hwb : w r ≤ B := by
      apply mul_le_mul_of_nonneg_left _ hell.le
      apply Real.cosh_le_cosh.mpr
      simpa only [abs_of_nonneg hr.1, abs_of_nonneg hR] using hr.2
    have hsq : w r * w r ≤ B ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb) (show 0 ≤ B + w r by linarith [hw r])]
    have hratio : w r / C ≤ (B ^ 2 / C) * (w r)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (hw r)).mpr
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsq hC.le
    have hf := actual_circle_C1_mass_le_mean_energy (fun theta => v (r, theta))
      (hv.comp (contDiff_const.prodMk contDiff_id)) (hperiod r)
    simp_rw [original_angular_slice_deriv v hv r] at hf
    rw [← hzero r] at hf
    change (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2) ≤
      ‖actualRadialCoefficient v 0 r‖ ^ 2 + C⁻¹ * A r at hf
    calc
      _ ≤ w r * (‖actualRadialCoefficient v 0 r‖ ^ 2 + C⁻¹ * A r) :=
        mul_le_mul_of_nonneg_left hf (hw r).le
      _ = w r * ‖actualRadialCoefficient v 0 r‖ ^ 2 + (w r / C) * A r := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := add_le_add le_rfl
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hratio (hA r))
  have hwc : Continuous w := continuous_const.mul Real.continuous_cosh
  have hwic : Continuous (fun r => (w r)⁻¹) := hwc.inv₀ fun r => (hw r).ne'
  have hmass := continuous_circle_interval_integral (fun p => ‖v p‖ ^ 2)
    (hv.continuous.norm.pow 2)
  have hac : Continuous A := continuous_circle_interval_integral
    (fun p => ‖fderiv ℝ v p (0, 1)‖ ^ 2)
    (((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2)
  have hm : IntervalIntegrable
      (fun r => w r * (∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2)) volume 0 R :=
    (hwc.mul hmass).intervalIntegrable 0 R
  have hmeanCont : Continuous (fun r => ‖actualRadialCoefficient v 0 r‖ ^ 2) :=
    (continuous_actualCoefficientIntegral v hv.continuous 0).norm.pow 2
  have hz : IntervalIntegrable
      (fun r => w r * ‖actualRadialCoefficient v 0 r‖ ^ 2) volume 0 R :=
    (hwc.mul hmeanCont).intervalIntegrable 0 R
  have ha : IntervalIntegrable (fun r => (B ^ 2 / C) * ((w r)⁻¹ * A r)) volume 0 R :=
    ((hwic.mul hac).const_mul _).intervalIntegrable 0 R
  have hsum : IntervalIntegrable (fun r => w r * ‖actualRadialCoefficient v 0 r‖ ^ 2 +
      (B ^ 2 / C) * ((w r)⁻¹ * A r)) volume 0 R := hz.add ha
  have hmBound := intervalIntegral.integral_mono_on hR hm hsum hpoint
  rw [intervalIntegral.integral_add hz ha, intervalIntegral.integral_const_mul] at hmBound
  have hmean := actual_zero_mode_half_mass_bound ell R hell.le hR v hv
  dsimp only [B, C, w, A] at hmBound
  linarith

end WP.V5.Stage1.FermiCollar
