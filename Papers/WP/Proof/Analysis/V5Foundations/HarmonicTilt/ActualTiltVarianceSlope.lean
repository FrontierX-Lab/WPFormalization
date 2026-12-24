import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltSecondMoments
/-! The positive tilted variance is exactly the derivative in the original
source saddle denominator, proved for the same actual normalized kernel. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma actual_tilt_mean_hasDerivAt {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    HasDerivAt (harmonicTiltMean Y)
      (deriv (harmonicPGF Y) ρ/harmonicPGF Y ρ+
        (ρ:ℂ)*((deriv (deriv (harmonicPGF Y)) ρ*harmonicPGF Y ρ-
          deriv (harmonicPGF Y) ρ*deriv (harmonicPGF Y) ρ)/(harmonicPGF Y ρ)^2)).re ρ := by
  let f := harmonicPGF Y
  have hF : AnalyticAt ℂ f (ρ:ℂ) :=
    ((harmonicPGF_diffOn hη hzero Y hY).mono Metric.ball_subset_closedBall).analyticAt
      (Metric.isOpen_ball.mem_nhds (by
        simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ] using hρR))
  have hZ : f ρ≠0 := by
    rw [show f ρ=(tiltedNormalizer Y ρ:ℂ) from harmonicPGF_eq_normalizer Y ρ]
    exact_mod_cast (actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.le hρR).ne'
  have hD := hF.deriv.differentiableAt.hasDerivAt.div hF.differentiableAt.hasDerivAt hZ
  have hM := (hasDerivAt_id (ρ:ℂ)).mul hD
  have hR := hM.real_of_complex
  convert hR using 1
  · funext x
    change x*(deriv f (x:ℂ)/f (x:ℂ)).re = ((x:ℂ)*(deriv f (x:ℂ)/f (x:ℂ))).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · simp only [id_eq,one_mul]
    rfl

lemma actual_tilt_variance_eq_slope {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    tiltedVariance Y ρ=ρ*deriv (harmonicTiltMean Y) ρ := by
  let f := harmonicPGF Y
  have hZ : f ρ≠0 := by
    rw [show f ρ=(tiltedNormalizer Y ρ:ℂ) from harmonicPGF_eq_normalizer Y ρ]
    exact_mod_cast (actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.le hρR).ne'
  have hv := actual_tilt_variance_complex hη hzero Y hY ρ hρ hρR
  have hm := actual_tilt_mean_complex hη hzero Y hY ρ hρ hρR
  rw [hm] at hv
  have he : ((ρ:ℂ)*deriv f ρ+(ρ:ℂ)^2*deriv (deriv f) ρ)/f ρ-
      ((ρ:ℂ)*deriv f ρ/f ρ)^2 =
      (ρ:ℂ)*(deriv f ρ/f ρ+(ρ:ℂ)*((deriv (deriv f) ρ*f ρ-deriv f ρ*deriv f ρ)/(f ρ)^2)) := by
    field_simp
    ring
  change (tiltedVariance Y ρ:ℂ)=_ at hv
  rw [he] at hv
  have hre := congrArg Complex.re hv
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hre
  rw [(actual_tilt_mean_hasDerivAt hη hzero Y hY ρ hρ hρR).deriv]
  exact hre

lemma actual_tilt_variance_pos {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    0 < tiltedVariance Y ρ := by
  have hq := (actual_tilt_law hη hzero Y hY ρ hρ hρR).1
  have hs := actual_tilt_variance_summable hη hzero Y hY ρ hρ hρR
  have hb := Summable.sum_le_tsum ({0,1}:Finset ℕ)
    (fun n _ => mul_nonneg (sq_nonneg _) (hq n).le) hs
  have he : (harmonicTiltMean Y ρ)^2*tiltedMass Y ρ 0+
      (1-harmonicTiltMean Y ρ)^2*tiltedMass Y ρ 1 ≤ tiltedVariance Y ρ := by
    simpa [tiltedVariance] using hb
  let c := min (tiltedMass Y ρ 0) (tiltedMass Y ρ 1)
  have hc : 0 < c := lt_min (hq 0) (hq 1)
  have h0 := mul_le_mul_of_nonneg_left (min_le_left (tiltedMass Y ρ 0) (tiltedMass Y ρ 1))
    (sq_nonneg (harmonicTiltMean Y ρ))
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (tiltedMass Y ρ 0) (tiltedMass Y ρ 1))
    (sq_nonneg (1-harmonicTiltMean Y ρ))
  change (harmonicTiltMean Y ρ)^2*c ≤ _ at h0
  change (1-harmonicTiltMean Y ρ)^2*c ≤ _ at h1
  have hmin := mul_nonneg hc.le (sq_nonneg (harmonicTiltMean Y ρ-1/2))
  nlinarith

end WP.V5.FoundationsTiltedSaddleProof
