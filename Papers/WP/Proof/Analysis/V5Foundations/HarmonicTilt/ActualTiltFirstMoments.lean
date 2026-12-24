import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltProbability
/-! Exact Euler moments at the actual tilt radius, rather than an assumed
mean dictionary. The original harmonicTiltMean is the first moment. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma actual_weighted_first_moment {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:|ρ| < 1+η) :
    HasSum (fun n:ℕ => (n:ℂ)*(harmonicMass Y n:ℂ)*(ρ:ℂ)^n)
      ((ρ:ℂ)*deriv (harmonicPGF Y) ρ) := by
  have hf := (harmonicPGF_diffOn hη hzero Y hY).mono Metric.ball_subset_closedBall
  have hA (z:ℂ) (hz:z∈Metric.ball 0 (1+η)) : AnalyticAt ℂ (harmonicPGF Y) z :=
    hf.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hz0 : (0:ℂ)∈Metric.ball 0 (1+η) := by simp only [Metric.mem_ball,dist_self];linarith
  have hD : DifferentiableOn ℂ (fun z => z*deriv (harmonicPGF Y) z) (Metric.ball 0 (1+η)) := by
    intro z hz
    exact (differentiableAt_id.mul (hA z hz).deriv.differentiableAt).differentiableWithinAt
  have hs := hasSum_coeff_on_ball _ (1+η) hD (ρ:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hρ)
  convert hs using 1
  ext n
  rw [harmonic_coeff_euler _ (hA 0 hz0) n]
  have he : WP.coeff (harmonicPGF Y) n=(harmonicMass Y n:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using harmonicPGF_realCoefficients Y hY n
  rw [he]

lemma actual_tilt_mean_hasSum {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    HasSum (fun n:ℕ => (n:ℝ)*tiltedMass Y ρ n) (harmonicTiltMean Y ρ) := by
  have hs := (actual_weighted_first_moment hη hzero Y hY ρ (by rw [abs_of_pos hρ];exact hρR)).div_const (harmonicPGF Y ρ)
  have hr := Complex.hasSum_re hs
  have he (n:ℕ) : (((n:ℝ)*tiltedMass Y ρ n:ℝ):ℂ)=
      ((n:ℂ)*(harmonicMass Y n:ℂ)*(ρ:ℂ)^n)/harmonicPGF Y ρ := by
    rw [harmonicPGF_eq_normalizer]
    unfold tiltedMass
    push_cast
    ring
  have heR : (((ρ:ℂ)*deriv (harmonicPGF Y) ρ)/harmonicPGF Y ρ).re = harmonicTiltMean Y ρ := by
    rw [mul_div_assoc,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,harmonicTiltMean]
  rw [heR] at hr
  convert hr using 1
  ext n
  rw [←he,Complex.ofReal_re]

lemma actual_tilt_mean_complex {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    (harmonicTiltMean Y ρ:ℂ)=(ρ:ℂ)*deriv (harmonicPGF Y) ρ/harmonicPGF Y ρ := by
  have hs := Complex.hasSum_ofReal.mpr (actual_tilt_mean_hasSum hη hzero Y hY ρ hρ hρR)
  have ht := (actual_weighted_first_moment hη hzero Y hY ρ (by rw [abs_of_pos hρ];exact hρR)).div_const (harmonicPGF Y ρ)
  apply hs.unique
  convert ht using 1
  ext n
  rw [harmonicPGF_eq_normalizer]
  unfold tiltedMass
  push_cast
  ring

end WP.V5.FoundationsTiltedSaddleProof
