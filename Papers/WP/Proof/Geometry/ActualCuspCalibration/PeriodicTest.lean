import Papers.WP.Proof.Geometry.ActualCompactCalibration.CuspError
import Papers.WP.Proof.Geometry.PeriodicCutoffs.Weight

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace WP.V5.Stage1.CuspCalibration
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition

/-- A literal compact smooth test with an exact period-one partition
weight. Its zero extension is inherited from the genuine positive-height
cutoff, rather than assumed on an abstract test object. -/
def periodicCuspTest (R : ℝ) (z : ℂ) : ℝ :=
  periodWeight 1 z.re * cuspCutoff R 1 z

theorem periodWeight_radialCutoff (u : ℝ) :
    periodWeight 1 u * radialCutoff u = periodWeight 1 u := by
  by_cases hu : |u| ≤ 1
  · rw [radialCutoff_one hu, mul_one]
  · have hz : periodWeight 1 u = 0 := by
      have h : 1 < |u| := lt_of_not_ge hu
      rcases lt_or_ge u 0 with hn | hp
      · exact periodWeight_zero_left 1 u zero_lt_one (by
          rw [abs_of_neg hn] at h
          linarith)
      · exact periodWeight_zero_right 1 u zero_lt_one (by
          rw [abs_of_nonneg hp] at h
          linarith)
    simp only [hz, zero_mul]

theorem periodicCuspTest_formula (R : ℝ) (z : ℂ) (hy : 0 < z.im) :
    periodicCuspTest R z =
      periodWeight 1 z.re * radialCutoff (Real.log z.im/R) := by
  simp only [periodicCuspTest, cuspCutoff, ite_eq_left hy, div_one,
    ← mul_assoc, periodWeight_radialCutoff]

theorem periodicCuspTest_bounds (R : ℝ) (z : ℂ) :
    0 ≤ periodicCuspTest R z ∧ periodicCuspTest R z ≤ periodWeight 1 z.re := by
  have he := periodWeight_bounds 1 z.re
  have hc := cuspCutoff_bounds R 1 z
  exact ⟨mul_nonneg he.1 hc.1, (mul_le_mul_of_nonneg_left hc.2 he.1).trans_eq (mul_one _)⟩

theorem periodicCuspTest_tsupport_subset (R : ℝ) :
    tsupport (periodicCuspTest R) ⊆ tsupport (cuspCutoff R 1) := by
  apply closure_mono
  intro z hz
  exact right_ne_zero_of_mul hz

theorem periodicCuspTest_contDiff (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (periodicCuspTest R) :=
  ((periodWeight_contDiff 1).comp Complex.reCLM.contDiff).mul
    (cuspCutoff_contDiff R 1 hR zero_lt_one)

theorem periodicCuspTest_hasCompactSupport (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (periodicCuspTest R) :=
  (cuspCutoff_hasCompactSupport R 1 hR zero_lt_one).of_isClosed_subset
    isClosed_closure (periodicCuspTest_tsupport_subset R)

theorem periodicCuspTest_tsupport_positive (R : ℝ) (hR : 0 < R) :
    tsupport (periodicCuspTest R) ⊆ {z : ℂ | 0 < z.im} :=
  (periodicCuspTest_tsupport_subset R).trans
    (cuspCutoff_tsupport_positive R 1 hR zero_lt_one)

/-- The vertical derivative retains the compact orbit-partition weight.
Discarding that weight would incorrectly require finite area of the
infinite periodic lift. -/
theorem periodicCuspTest_vertical_derivative (R : ℝ) (z : ℂ) (hy : 0 < z.im) :
    fderiv ℝ (periodicCuspTest R) z Complex.I =
      periodWeight 1 z.re * deriv radialCutoff (Real.log z.im/R) / (R*z.im) := by
  have he := ((periodWeight_contDiff 1).differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt
  have hx := ((radialCutoff_contDiff.differentiable (by simp)
    (Real.log z.im/R)).hasDerivAt).comp_hasFDerivAt z
    (((Real.hasDerivAt_log hy.ne').comp_hasFDerivAt z
      Complex.imCLM.hasFDerivAt).mul_const R⁻¹)
  have h := he.mul hx
  change HasFDerivAt (fun w : ℂ => periodWeight 1 w.re *
    radialCutoff (Real.log w.im/R)) _ z at h
  have hf : periodicCuspTest R =ᶠ[𝓝 z]
      (fun w : ℂ => periodWeight 1 w.re * radialCutoff (Real.log w.im/R)) := by
    filter_upwards [(Complex.continuous_im.tendsto z).eventually (Ioi_mem_nhds hy)] with w hw
    exact periodicCuspTest_formula R w hw
  rw [hf.fderiv_eq, h.fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, smul_eq_mul, Function.comp_apply]
  ring

theorem periodicCuspTest_error_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ z : ℂ, 0 < z.im →
      |fderiv ℝ (periodicCuspTest R) z Complex.I / z.im| ≤
        C/R * (periodWeight 1 z.re / z.im^2) := by
  obtain ⟨C,hC,hd⟩ := radialCutoff_derivative_bounded
  refine ⟨C,hC,fun R hR z hy => ?_⟩
  rw [periodicCuspTest_vertical_derivative R z hy, div_div, abs_div,
    abs_of_pos (mul_pos (mul_pos hR hy) hy), abs_mul,
    abs_of_nonneg (periodWeight_bounds 1 z.re).1]
  calc
    _ ≤ (periodWeight 1 z.re * C) / (R*z.im*z.im) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hd _)
        (periodWeight_bounds 1 z.re).1) (by positivity)
    _ = _ := by field_simp

/-- At each fixed point the actual tests eventually equal the ACTUAL
partition weight, not one. The orbit sum, separately proved, is one. -/
theorem periodicCuspTest_eventually_weight (z : ℂ) (hy : 0 < z.im) :
    ∀ᶠ n : ℕ in atTop,
      periodicCuspTest (n+1 : ℝ) z = periodWeight 1 z.re := by
  filter_upwards [radialCutoff_scaled_eventually_one (Real.log z.im)] with n hn
  rw [periodicCuspTest_formula _ z hy, hn, mul_one]

end WP.V5.Stage1.CuspCalibration
