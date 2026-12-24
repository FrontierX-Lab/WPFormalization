import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.OriginalOuterExtension

/-! The actual inward profiles have summable value and both Euclidean
first-derivative square integrals on the physical radial interval. This is
proved from the original trace and outer energy, not assumed as an H1 input. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem collarConformalCoordinate_monotone (ell : ℝ) (hell : 0 < ell) :
    Monotone (collarConformalCoordinate ell) := by
  apply monotone_of_deriv_nonneg ((contDiff_collarConformalCoordinate ell hell.ne').differentiable
    (by norm_num))
  intro r
  rw [(hasDerivAt_collarConformalCoordinate ell r hell.ne').deriv]
  positivity

theorem inwardFourierProfiles_norm_le (ell R : ℝ) (hell : 0 < ell)
    (c : ℤ → ℂ) (k : ℤ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    ‖inwardFourierProfiles ell R c k r‖ ≤ ‖c k‖ := by
  have hm := collarConformalCoordinate_monotone ell hell
  have h0 : collarConformalCoordinate ell 0 = 0 := by
    simp only [collarConformalCoordinate, intervalIntegral.integral_same]
  have hx : 0 ≤ collarConformalCoordinate ell r := by simpa only [h0] using hm hr.1
  have hT := hm hr.2
  have ha : 0 ≤ 2 * Real.pi * |(k : ℝ)| := by positivity
  have hcosh : Real.cosh (2 * Real.pi * |(k : ℝ)| * collarConformalCoordinate ell r) ≤
      Real.cosh (2 * Real.pi * |(k : ℝ)| * collarConformalCoordinate ell R) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg ha hx),
      abs_of_nonneg (mul_nonneg ha (hx.trans hT))]
    exact mul_le_mul_of_nonneg_left hT ha
  have hprof : |freeModeProfile (2 * Real.pi * |(k : ℝ)|)
      (collarConformalCoordinate ell R) (collarConformalCoordinate ell r)| ≤ 1 := by
    unfold freeModeProfile
    rw [abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
    exact (div_le_one (Real.cosh_pos _)).mpr hcosh
  change ‖((freeModeProfile _ _ _ : ℝ) : ℂ) * c k‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hprof (norm_nonneg _)).trans_eq (one_mul _)

theorem inwardFourierProfiles_value_integral_le (ell R : ℝ) (hell : 0 < ell)
    (hR : 0 ≤ R) (c : ℤ → ℂ) (k : ℤ) :
    (∫ r in Ioo 0 R, ‖inwardFourierProfiles ell R c k r‖ ^ 2) ≤ R * ‖c k‖ ^ 2 := by
  rw [show volume.restrict (Ioo (0 : ℝ) R) = volume.restrict (Ioc (0 : ℝ) R) from
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hR]
  have hc := (contDiff_inwardFourierProfiles ell R hell.ne' c k).continuous.norm.pow 2
  have hi := intervalIntegral.integral_mono_on (μ := volume) hR
      (hc.intervalIntegrable 0 R)
      (intervalIntegrable_const) (fun r hr =>
        pow_le_pow_left₀ (norm_nonneg _) (inwardFourierProfiles_norm_le ell R hell c k hr) 2)
  simpa only [Pi.pow_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi

/-- Radial and angular parts are controlled separately by the actual
physical mode energy. The constants depend only on the fixed cylinder. -/
theorem physicalModeEnergy_controls_cell (ell R a : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    (∫ r in Ioo 0 R, ‖deriv u r‖ ^ 2) ≤ ell⁻¹ * physicalModeEnergy ell a 0 R u ∧
    (∫ r in Ioo 0 R, a ^ 2 * ‖u r‖ ^ 2) ≤
      (ell * Real.cosh R) * physicalModeEnergy ell a 0 R u := by
  have hcont : Continuous (fun r => ell * Real.cosh r * ‖deriv u r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * ‖u r‖ ^ 2) :=
    ((continuous_const.mul Real.continuous_cosh).mul
      ((hu.continuous_deriv le_rfl).norm.pow 2)).add
        (((continuous_conformal_density ell hell.ne').mul continuous_const).mul
          (hu.continuous.norm.pow 2))
  have hmeas : volume.restrict (Ioo (0 : ℝ) R) = volume.restrict (Ioc (0 : ℝ) R) :=
    restrict_Ioo_eq_restrict_Ioc
  constructor
  · rw [hmeas, ← intervalIntegral.integral_of_le hR]
    unfold physicalModeEnergy
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ := volume) hR
      (((hu.continuous_deriv le_rfl).norm.pow 2).intervalIntegrable 0 R)
      ((continuous_const.mul hcont).intervalIntegrable 0 R)
    intro r _
    have hq : ell ≤ ell * Real.cosh r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh r) hell.le
    have hpos : 0 < ell * Real.cosh r := mul_pos hell (Real.cosh_pos r)
    change ‖deriv u r‖ ^ 2 ≤ ell⁻¹ * _
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hell).mpr
    rw [mul_comm]
    nlinarith [mul_nonneg (inv_nonneg.mpr hpos.le) (mul_nonneg (sq_nonneg a) (sq_nonneg ‖u r‖)),
      mul_le_mul_of_nonneg_right hq (sq_nonneg ‖deriv u r‖)]
  · rw [hmeas, ← intervalIntegral.integral_of_le hR]
    unfold physicalModeEnergy
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ := volume) hR
      ((continuous_const.mul (hu.continuous.norm.pow 2)).intervalIntegrable 0 R)
      ((continuous_const.mul hcont).intervalIntegrable 0 R)
    intro r hr
    have hpos : 0 < ell * Real.cosh r := mul_pos hell (Real.cosh_pos r)
    have hq : ell * Real.cosh r ≤ ell * Real.cosh R := by
      apply mul_le_mul_of_nonneg_left _ hell.le
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg hr.1, abs_of_nonneg hR]
      exact hr.2
    calc
      a ^ 2 * ‖u r‖ ^ 2 = (ell * Real.cosh r) *
          ((ell * Real.cosh r)⁻¹ * a ^ 2 * ‖u r‖ ^ 2) := by field_simp
      _ ≤ (ell * Real.cosh R) *
          (ell * Real.cosh r * ‖deriv u r‖ ^ 2 +
            (ell * Real.cosh r)⁻¹ * a ^ 2 * ‖u r‖ ^ 2) := by
        apply mul_le_mul hq (le_add_of_nonneg_left (by positivity)) (by positivity)
          (by positivity)

end WP.V5.Stage1.FermiCollar
