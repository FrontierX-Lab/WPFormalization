import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualModerateMean
/-! The actual log normalizer has derivative equal to actual mean/radius. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open WP WP.Analysis WP.V5.Task2.Foundations WP.V5.FoundationsTiltedSaddleProof Set

lemma actual_log_normalizer_hasDerivAt {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    HasDerivAt (fun t:ℝ => Real.log (tiltedNormalizer Y t))
      (harmonicTiltMean Y ρ/ρ) ρ := by
  have hF : AnalyticAt ℂ (harmonicPGF Y) (ρ:ℂ) := ((harmonicPGF_diffOn hη hzero Y hY).mono Metric.ball_subset_closedBall).analyticAt
    (Metric.isOpen_ball.mem_nhds (by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ] using hρR))
  have hDZ := hF.differentiableAt.hasDerivAt.real_of_complex
  change HasDerivAt (tiltedNormalizer Y) (deriv (harmonicPGF Y) ρ).re ρ at hDZ
  have hZ := actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.le hρR
  have hMean := actual_tilt_mean_complex hη hzero Y hY ρ hρ hρR
  rw [harmonicPGF_eq_normalizer] at hMean
  have hComplex := (eq_div_iff (by exact_mod_cast hZ.ne' : (tiltedNormalizer Y ρ:ℂ)≠0)).mp hMean
  have hReal := congrArg Complex.re hComplex
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at hReal
  have hid : (deriv (harmonicPGF Y) ρ).re/tiltedNormalizer Y ρ=harmonicTiltMean Y ρ/ρ :=
    (div_eq_div_iff hZ.ne' hρ.ne').mpr (by nlinarith)
  simpa only [hid] using hDZ.log hZ.ne'

lemma actual_tilt_normalizer_at_one (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) :
    tiltedNormalizer Y 1=1 := by
  unfold tiltedNormalizer
  norm_num only [Complex.ofReal_one,harmonicPGF_one Y hY,Complex.one_re]

end WP.V5.FoundationsModerateCentralProof
