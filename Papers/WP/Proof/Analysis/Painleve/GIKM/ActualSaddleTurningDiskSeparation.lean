import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelNormalTraces

/-! Uniform saddle matching bounds on the original Airy turning disk. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- The original saddle density has the Gaussian width bound in its own parameter. -/
theorem actualSaddleIntegrand_L1_le {a : ℝ} (ha : 1 ≤ a) :
    (∫ q : ℝ, ‖actualSaddleIntegrand a q‖) ≤ (a / saddleWidth a) *
      Real.exp (-(48 / 5 : ℝ) * saddleScale a) * ∫ q : ℝ, saddleGaussianBound q := by
  have ha₀ : 0 < a := by linarith
  have hw := saddleWidth_pos ha₀
  have hW : 1 ≤ saddleWidth a := ha.trans (saddleWidth_ge ha)
  let C := a * Real.exp (-(48 / 5 : ℝ) * saddleScale a)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPhase : (2 * kapaevG a a).re = -(48 / 5 : ℝ) * saddleScale a := by
    rw [kapaevG_saddle ha₀]
    norm_num [Complex.mul_re]
    ring
  have hScaled (q : ℝ) : ‖actualSaddleIntegrand a (q / saddleWidth a)‖ =
      C * ‖saddleScaledDensity (saddleWidth a) q‖ := by
    rw [actualSaddleIntegrand_scaled ha₀, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha₀, Complex.norm_exp, hPhase]
  have hMeasure := Measure.integral_comp_div
    (fun q : ℝ => ‖actualSaddleIntegrand a q‖) (saddleWidth a)
  simp_rw [hScaled] at hMeasure
  rw [abs_of_pos hw, integral_const_mul, smul_eq_mul] at hMeasure
  have hGaussian : (∫ q : ℝ, ‖saddleScaledDensity (saddleWidth a) q‖) ≤
      ∫ q : ℝ, saddleGaussianBound q :=
    integral_mono ((saddleScaledDensity_integrable hw).norm) saddleGaussianBound_integrable
      (saddleScaledDensity_bound hW)
  calc
    _ ≤ (C * ∫ q : ℝ, saddleGaussianBound q) / saddleWidth a := by
      apply (le_div_iff₀ hw).mpr
      rw [mul_comm _ (saddleWidth a), ← hMeasure]
      exact mul_le_mul_of_nonneg_left hGaussian hC
    _ = _ := by
      dsimp [C]
      ring

/-- The entire original Airy disk lies in the analytic complement of the saddle. -/
theorem saddleTurningDisk_mem_offContour {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : ‖z + (2 * a : ℝ)‖ ≤ a) : z ∈ saddleOffContour a := by
  rintro ⟨q, rfl⟩
  have hZ := (Complex.re_le_norm _).trans hz
  rw [Complex.add_re, Complex.ofReal_re] at hZ
  linarith [saddleContour_re_lower ha q]

/-- The original saddle transform has its Gaussian width bound throughout the left half-plane. -/
theorem norm_actualSaddleCauchy_leftHalfPlane_le {a : ℝ} (ha : 1 ≤ a) {z : ℂ}
    (hz : z.re ≤ -a) :
    ‖actualSaddleCauchy a z‖ ≤ (Real.exp (-(48 / 5 : ℝ) * saddleScale a) / (2 * saddleWidth a)) *
      ∫ q : ℝ, saddleGaussianBound q := by
  have ha₀ : 0 < a := by linarith
  have hw := saddleWidth_pos ha₀
  have hDist (q : ℝ) : 2 * a ≤ ‖saddleContour a q - z‖ := by
    have h := Complex.re_le_norm (saddleContour a q - z)
    rw [Complex.sub_re] at h
    linarith [saddleContour_re_lower ha₀ q]
  have hInt := (actualSaddleIntegrand_integrable ha₀).norm.div_const (2 * a)
  have hBound (q : ℝ) : ‖actualSaddleIntegrand a q / (saddleContour a q - z)‖ ≤
      ‖actualSaddleIntegrand a q‖ / (2 * a) := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hDist q)
  calc
    _ ≤ ∫ q : ℝ, ‖actualSaddleIntegrand a q‖ / (2 * a) :=
      norm_integral_le_of_norm_le hInt (.of_forall hBound)
    _ = (∫ q : ℝ, ‖actualSaddleIntegrand a q‖) / (2 * a) := integral_div _ _
    _ ≤ ((a / saddleWidth a) * Real.exp (-(48 / 5 : ℝ) * saddleScale a) *
        ∫ q : ℝ, saddleGaussianBound q) / (2 * a) :=
      div_le_div_of_nonneg_right (actualSaddleIntegrand_L1_le ha) (by positivity)
    _ = _ := by field_simp [ha₀.ne', hw.ne']

/-- On the full original turning disk, the actual saddle Cauchy transform
is uniformly small with its original Gaussian exponential and width. -/
theorem norm_actualSaddleCauchy_turningDisk_le {a : ℝ} (ha : 1 ≤ a) {z : ℂ}
    (hz : ‖z + (2 * a : ℝ)‖ ≤ a) :
    ‖actualSaddleCauchy a z‖ ≤ (Real.exp (-(48 / 5 : ℝ) * saddleScale a) / (2 * saddleWidth a)) *
      ∫ q : ℝ, saddleGaussianBound q := by
  have hzRe := (Complex.re_le_norm _).trans hz
  rw [Complex.add_re, Complex.ofReal_re] at hzRe
  exact norm_actualSaddleCauchy_leftHalfPlane_le ha (by linarith only [hzRe])

/-- The same model is analytic at every point of the original Airy disk. -/
theorem actualSaddleModel_analyticAt_turningDisk {a : ℝ} (ha : 0 < a) (σ : ℂ) {z : ℂ}
    (hz : ‖z + (2 * a : ℝ)‖ ≤ a) : AnalyticAt ℂ (actualSaddleModel a σ) z :=
  actualSaddleModel_analytic ha σ z (saddleTurningDisk_mem_offContour ha hz)

end WP.Analysis.PainleveKapaevSaddleActual
