import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ComplexHalfCollarMass

/-! Free-waist complex radial mass with a genuine nonzero outer endpoint.
The source physical endpoint coefficient is two; the radial energy coefficient
eight follows from the already proved zero-endpoint inequality. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

theorem complex_halfCollar_mass_le_endpoint_energy (ell R : ℝ) (hell : 0 ≤ ell) (hR : 0 ≤ R)
    (u du : ℝ → ℂ) (huc : Continuous u) (hdc : Continuous du)
    (hdu : ∀ r, HasDerivAt u (du r) r) :
    (∫ r in 0..R, ell * Real.cosh r * ‖u r‖ ^ 2) ≤
      2 * ell * Real.sinh R * ‖u R‖ ^ 2 +
        8 * ∫ r in 0..R, ell * Real.cosh r * ‖du r‖ ^ 2 := by
  have hv := complex_halfCollar_mass_le_four_energy ell R hell hR
    (fun r => u r - u R) du (huc.sub continuous_const) hdc
    (fun r => (hdu r).sub_const (u R)) (sub_self _)
  have hpoint (r : ℝ) : ‖u r‖ ^ 2 ≤ 2 * ‖u r - u R‖ ^ 2 + 2 * ‖u R‖ ^ 2 := by
    have h := norm_add_le (u r - u R) (u R)
    rw [sub_add_cancel] at h
    nlinarith [norm_nonneg (u r), norm_nonneg (u r - u R), norm_nonneg (u R),
      sq_nonneg (‖u r - u R‖ - ‖u R‖)]
  have hw : Continuous (fun r => ell * Real.cosh r) := continuous_const.mul Real.continuous_cosh
  have hf : IntervalIntegrable (fun r => ell * Real.cosh r * ‖u r‖ ^ 2) volume 0 R :=
    (hw.mul (huc.norm.pow 2)).intervalIntegrable 0 R
  have hg : IntervalIntegrable
      (fun r => ell * Real.cosh r * (2 * ‖u r - u R‖ ^ 2 + 2 * ‖u R‖ ^ 2)) volume 0 R :=
    (hw.mul ((continuous_const.mul ((huc.sub continuous_const).norm.pow 2)).add
      continuous_const)).intervalIntegrable 0 R
  have hm := intervalIntegral.integral_mono_on hR hf hg (fun r _ =>
    mul_le_mul_of_nonneg_left (hpoint r) (mul_nonneg hell (Real.cosh_pos r).le))
  have hfun : (fun r => ell * Real.cosh r * (2 * ‖u r - u R‖ ^ 2 + 2 * ‖u R‖ ^ 2)) =
      (fun r => 2 * (ell * Real.cosh r * ‖u r - u R‖ ^ 2) +
        (2 * ell * ‖u R‖ ^ 2) * Real.cosh r) := by
    funext r
    ring
  rw [hfun] at hm
  have hfirst : IntervalIntegrable
      (fun r => 2 * (ell * Real.cosh r * ‖u r - u R‖ ^ 2)) volume 0 R :=
    ((hw.mul ((huc.sub continuous_const).norm.pow 2)).const_mul 2).intervalIntegrable 0 R
  have hsecond : IntervalIntegrable
      (fun r => (2 * ell * ‖u R‖ ^ 2) * Real.cosh r) volume 0 R :=
    (Real.continuous_cosh.const_mul _).intervalIntegrable 0 R
  have hc : (∫ r in (0 : ℝ)..R, Real.cosh r) = Real.sinh R := by
    simpa only [Real.sinh_zero, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r (_ : r ∈ uIcc (0 : ℝ) R) => Real.hasDerivAt_sinh r)
        (Real.continuous_cosh.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_add hfirst hsecond,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc] at hm
  nlinarith

end WP.V5.Stage1.FermiCollar
