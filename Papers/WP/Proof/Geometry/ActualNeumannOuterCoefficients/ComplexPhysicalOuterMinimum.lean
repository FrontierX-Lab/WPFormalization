import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.PhysicalOuterMinimum

/-! Full complex physical outer profiles. The minimum is evaluated on the
original radial function, not a supplied inverse-coordinate representation. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

private theorem physicalModeEnergy_real_imag (ell a R : ℝ) (hell : ell ≠ 0)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    physicalModeEnergy ell a R (R + 1) u =
      (∫ r in R..R + 1, ell * Real.cosh r * deriv (fun x => (u x).re) r ^ 2 +
        (ell * Real.cosh r)⁻¹ * a ^ 2 * (u r).re ^ 2) +
      (∫ r in R..R + 1, ell * Real.cosh r * deriv (fun x => (u x).im) r ^ 2 +
        (ell * Real.cosh r)⁻¹ * a ^ 2 * (u r).im ^ 2) := by
  have hre : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have him : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  have hiRe : IntervalIntegrable (fun r =>
      ell * Real.cosh r * deriv (fun x => (u x).re) r ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * (u r).re ^ 2) volume R (R + 1) :=
    (((continuous_const.mul Real.continuous_cosh).mul
      ((hre.continuous_deriv le_rfl).pow 2)).add
      (((continuous_conformal_density ell hell).mul continuous_const).mul
        (hre.continuous.pow 2))).intervalIntegrable R (R + 1)
  have hiIm : IntervalIntegrable (fun r =>
      ell * Real.cosh r * deriv (fun x => (u x).im) r ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * (u r).im ^ 2) volume R (R + 1) :=
    (((continuous_const.mul Real.continuous_cosh).mul
      ((him.continuous_deriv le_rfl).pow 2)).add
      (((continuous_conformal_density ell hell).mul continuous_const).mul
        (him.continuous.pow 2))).intervalIntegrable R (R + 1)
  rw [← intervalIntegral.integral_add hiRe hiIm]
  apply intervalIntegral.integral_congr
  intro r _
  have hdRe : deriv (fun x => (u x).re) r = (deriv u r).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (((hu.differentiable (by norm_num)) r).hasDerivAt)).deriv
  have hdIm : deriv (fun x => (u x).im) r = (deriv u r).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
      (((hu.differentiable (by norm_num)) r).hasDerivAt)).deriv
  dsimp only
  rw [hdRe, hdIm]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem complex_physical_outer_mode_minimum (ell a R : ℝ) (hell : 0 < ell)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    modeLogDerivative a (outerStripConformalLength ell R) * ‖u R‖ ^ 2 ≤
      physicalModeEnergy ell a R (R + 1) u := by
  have hr := real_physical_outer_mode_minimum ell a R hell (fun x => (u x).re)
    (Complex.reCLM.contDiff.comp hu)
  have hi := real_physical_outer_mode_minimum ell a R hell (fun x => (u x).im)
    (Complex.imCLM.contDiff.comp hu)
  rw [physicalModeEnergy_real_imag ell a R hell.ne' u hu,
    Complex.sq_norm, Complex.normSq_apply]
  nlinarith

theorem arbitrary_physical_mode_transfer (ell a R : ℝ) (hell : 0 < ell) (ha : 0 ≤ a)
    (hwide : 1 ≤ a * outerStripConformalLength ell R)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    physicalModeEnergy ell a 0 R
      (complexFreeMode a (collarConformalCoordinate ell R) (u R) ∘
        collarConformalCoordinate ell) ≤
      2 * physicalModeEnergy ell a R (R + 1) u := by
  rw [physicalModeEnergy_inner ell a R hell.ne' _ (contDiff_complexFreeMode _ _ _),
    complexFreeMode_energy]
  have hlower := complex_physical_outer_mode_minimum ell a R hell u hu
  have heq : modeLogDerivative a (outerStripConformalLength ell R) =
      a * Real.tanh (a * outerStripConformalLength ell R) := by
    rw [modeLogDerivative, Real.tanh_eq_sinh_div_cosh]
    ring
  rw [heq] at hlower
  have hhalf := half_le_tanh_of_one_le (a * outerStripConformalLength ell R) hwide
  have hupper := (Real.tanh_lt_one (a * collarConformalCoordinate ell R)).le
  have hleft : a * Real.tanh (a * collarConformalCoordinate ell R) * ‖u R‖ ^ 2 ≤
      a * ‖u R‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hupper) (sq_nonneg _)
  have hright : a / 2 * ‖u R‖ ^ 2 ≤ physicalModeEnergy ell a R (R + 1) u := by
    apply le_trans _ hlower
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

/-- The coefficient at the original physical matching boundary r=R supplies
the complete inward profile. The zero mode is retained, with zero inner energy. -/
theorem original_physical_mode_transfer (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (k : ℤ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (complexFreeMode (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) (u R) ∘
        collarConformalCoordinate ell) ≤
      2 * physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) R (R + 1) u := by
  by_cases hk : k = 0
  · subst k
    rw [physicalModeEnergy_inner ell _ R hell.ne' _ (contDiff_complexFreeMode _ _ _),
      complexFreeMode_energy]
    simp only [Int.cast_zero, abs_zero, mul_zero, Real.tanh_zero, zero_mul]
    have hn := complex_physical_outer_mode_minimum ell 0 R hell u hu
    simp only [modeLogDerivative, zero_mul, Real.sinh_zero, zero_div] at hn
    linarith
  · have hT := outerStripConformalLength_ge_one ell R hell hR hsmall
    have ha := nonzero_fourier_frequency_ge_one k hk
    exact arbitrary_physical_mode_transfer ell _ R hell (by linarith)
      (one_le_mul_of_one_le_of_one_le ha hT) u hu

end WP.V5.Stage1.FermiCollar
