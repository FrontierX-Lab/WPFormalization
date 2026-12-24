import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.ComplexModeMinimum

/-! The paper's modewise inward-extension/outer-strip comparison, with its
physical conformal length and period-one frequency. No extension estimate or
wanted trace bound is assumed. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem half_le_tanh_of_one_le (x : ℝ) (hx : 1 ≤ x) : (1 / 2 : ℝ) ≤ Real.tanh x := by
  have he : (3 : ℝ) ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have hm : 3 * Real.exp (-x) ≤ Real.exp x := by
    calc
      _ ≤ Real.exp (2 * x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos (-x)).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith

/-- Any outer C1 profile with the SAME full trace pays at least half the
largest possible inward free-waist extension energy. -/
theorem free_mode_extension_le_twice_outer_energy (a Tin Tout : ℝ) (ha : 0 ≤ a)
    (hTout : 0 ≤ Tout) (hwide : 1 ≤ a * Tout) (c : ℂ)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) (htrace : u Tout = c) :
    complexModeEnergy a Tin (complexFreeMode a Tin c) ≤ 2 * complexModeEnergy a Tout u := by
  rw [complexFreeMode_energy]
  have hlower := complexModeEnergy_lower_bound a Tout hTout u hu
  rw [htrace] at hlower
  have hhalf := half_le_tanh_of_one_le (a * Tout) hwide
  have hupper := (Real.tanh_lt_one (a * Tin)).le
  have hleft : a * Real.tanh (a * Tin) * ‖c‖ ^ 2 ≤ a * ‖c‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hupper) (sq_nonneg _)
  have hright : a / 2 * ‖c‖ ^ 2 ≤ complexModeEnergy a Tout u := by
    apply le_trans _ hlower
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

def outerStripConformalLength (ell R : ℝ) : ℝ :=
  ∫ r in R..R + 1, (ell * Real.cosh r)⁻¹

theorem cosh_le_exp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
  linarith

theorem exp_le_two_cosh (x : ℝ) : Real.exp x ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- True physical dt=dr/(ell*cosh r) on the actual outer unit strip.
Its lower bound is c/b at circumference b=ell*cosh R. -/
theorem outerStripConformalLength_lower_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R) :
    (2 * Real.exp 1 * (ell * Real.cosh R))⁻¹ ≤ outerStripConformalLength ell R := by
  have hden : 0 < 2 * Real.exp 1 * (ell * Real.cosh R) := by positivity
  have hc : Continuous (fun r : ℝ => (ell * Real.cosh r)⁻¹) :=
    (continuous_const.mul Real.continuous_cosh).inv₀
      (fun r => ne_of_gt (mul_pos hell (Real.cosh_pos r)))
  have hpoint (r : ℝ) (hr : r ∈ Icc R (R + 1)) :
      (2 * Real.exp 1 * (ell * Real.cosh R))⁻¹ ≤ (ell * Real.cosh r)⁻¹ := by
    have hcosh : Real.cosh r ≤ 2 * Real.exp 1 * Real.cosh R := by
      calc
        _ ≤ Real.exp r := cosh_le_exp_of_nonneg r (hR.trans hr.1)
        _ ≤ Real.exp (R + 1) := Real.exp_le_exp.mpr hr.2
        _ = Real.exp R * Real.exp 1 := Real.exp_add R 1
        _ ≤ (2 * Real.cosh R) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (exp_le_two_cosh R) (Real.exp_pos 1).le
        _ = _ := by ring
    have hbound : ell * Real.cosh r ≤ 2 * Real.exp 1 * (ell * Real.cosh R) := by
      nlinarith
    simpa only [one_div] using
      (one_div_le_one_div_of_le (mul_pos hell (Real.cosh_pos r)) hbound)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (show R ≤ R + 1 by linarith)
    (continuous_const.intervalIntegrable R (R + 1)) (hc.intervalIntegrable R (R + 1)) hpoint
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul,
    outerStripConformalLength] using hmono

theorem outerStripConformalLength_ge_one (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹) :
    1 ≤ outerStripConformalLength ell R := by
  have hd : 0 < 2 * Real.exp 1 * (ell * Real.cosh R) := by positivity
  have hb : 2 * Real.exp 1 * (ell * Real.cosh R) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * Real.exp 1 by positivity)
    simpa only [mul_inv_cancel₀ (ne_of_gt (show 0 < 2 * Real.exp 1 by positivity))] using h
  have hi : 1 ≤ (2 * Real.exp 1 * (ell * Real.cosh R))⁻¹ := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le hd hb
  exact hi.trans (outerStripConformalLength_lower_bound ell R hell hR)

/-- Nonzero integer modes use the original 2*pi*|k| frequency, with period one. -/
theorem nonzero_fourier_frequency_ge_one (k : ℤ) (hk : k ≠ 0) :
    1 ≤ 2 * Real.pi * |(k : ℝ)| := by
  have hi : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hr : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hi
  nlinarith [Real.pi_gt_three]

/-- The actual small-circumference outer strip supplies the mode comparison
uniformly in the FULL complex trace and all inward lengths. -/
theorem physical_outer_strip_mode_transfer (ell R Tin : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (k : ℤ) (hk : k ≠ 0) (c : ℂ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (htrace : u (outerStripConformalLength ell R) = c) :
    complexModeEnergy (2 * Real.pi * |(k : ℝ)|) Tin
      (complexFreeMode (2 * Real.pi * |(k : ℝ)|) Tin c) ≤
        2 * complexModeEnergy (2 * Real.pi * |(k : ℝ)|)
          (outerStripConformalLength ell R) u := by
  have hT := outerStripConformalLength_ge_one ell R hell hR hsmall
  have ha := nonzero_fourier_frequency_ge_one k hk
  exact free_mode_extension_le_twice_outer_energy _ Tin _ (by linarith) (by linarith)
    (one_le_mul_of_one_le_of_one_le ha hT) c u hu htrace

end WP.V5.Stage1.FermiCollar
