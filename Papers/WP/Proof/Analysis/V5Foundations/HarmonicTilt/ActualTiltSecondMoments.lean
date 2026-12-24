import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltFirstMoments
/-! The centered variance is the literal second centered moment of the
proved actual tilted law. Exact analytic Euler identities give its formula. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

def tiltedVariance (Y ρ:ℝ) : ℝ :=
  ∑' n:ℕ,((n:ℝ)-harmonicTiltMean Y ρ)^2*tiltedMass Y ρ n

lemma actual_weighted_second_moment {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:|ρ| < 1+η) :
    HasSum (fun n:ℕ => (n:ℂ)^2*(harmonicMass Y n:ℂ)*(ρ:ℂ)^n)
      ((ρ:ℂ)*deriv (harmonicPGF Y) ρ+(ρ:ℂ)^2*deriv (deriv (harmonicPGF Y)) ρ) := by
  let f := harmonicPGF Y
  let g : ℂ→ℂ := fun z => z*deriv f z
  have hf := (harmonicPGF_diffOn hη hzero Y hY).mono Metric.ball_subset_closedBall
  have hA (z:ℂ) (hz:z∈Metric.ball 0 (1+η)) : AnalyticAt ℂ f z := hf.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hG (z:ℂ) (hz:z∈Metric.ball 0 (1+η)) : AnalyticAt ℂ g z := analyticAt_id.mul (hA z hz).deriv
  have hz0 : (0:ℂ)∈Metric.ball 0 (1+η) := by simp only [Metric.mem_ball,dist_self];linarith
  have hzρ : (ρ:ℂ)∈Metric.ball 0 (1+η) := by simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hρ
  have hD : DifferentiableOn ℂ (fun z => z*deriv g z) (Metric.ball 0 (1+η)) := by
    intro z hz
    exact (differentiableAt_id.mul (hG z hz).deriv.differentiableAt).differentiableWithinAt
  have hd : deriv g (ρ:ℂ)=deriv f ρ+(ρ:ℂ)*deriv (deriv f) ρ := by
    exact ((hasDerivAt_id (ρ:ℂ)).mul (hA ρ hzρ).deriv.differentiableAt.hasDerivAt).deriv.trans (by simp only [id_eq,one_mul])
  have hs := hasSum_coeff_on_ball _ (1+η) hD (ρ:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hρ)
  rw [hd] at hs
  have hc (n:ℕ) : WP.coeff f n=(harmonicMass Y n:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using harmonicPGF_realCoefficients Y hY n
  convert hs using 1
  · ext n
    rw [harmonic_coeff_euler _ (hG 0 hz0) n,harmonic_coeff_euler _ (hA 0 hz0) n,hc]
    ring
  · dsimp [f]
    ring

lemma actual_tilt_centered_square_hasSum {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    HasSum (fun n:ℕ => Complex.ofReal (((n:ℝ)-harmonicTiltMean Y ρ)^2*tiltedMass Y ρ n))
      (((ρ:ℂ)*deriv (harmonicPGF Y) ρ+(ρ:ℂ)^2*deriv (deriv (harmonicPGF Y)) ρ)/harmonicPGF Y ρ-
        (harmonicTiltMean Y ρ:ℂ)^2) := by
  have h0 := Complex.hasSum_ofReal.mpr (actual_tilt_law hη hzero Y hY ρ hρ hρR).2
  have h1 := Complex.hasSum_ofReal.mpr (actual_tilt_mean_hasSum hη hzero Y hY ρ hρ hρR)
  have h2 := (actual_weighted_second_moment hη hzero Y hY ρ (by rw [abs_of_pos hρ];exact hρR)).div_const (harmonicPGF Y ρ)
  have he (n:ℕ) : ((n:ℂ)^2*(harmonicMass Y n:ℂ)*(ρ:ℂ)^n)/harmonicPGF Y ρ=
      ((n:ℂ)^2*(tiltedMass Y ρ n:ℂ)) := by
    rw [harmonicPGF_eq_normalizer]
    unfold tiltedMass
    push_cast
    ring
  simp_rw [he] at h2
  have hs := (h2.sub (h1.mul_left (2*(harmonicTiltMean Y ρ:ℂ)))).add
    (h0.mul_left ((harmonicTiltMean Y ρ:ℂ)^2))
  convert hs using 1
  · ext n
    push_cast
    ring
  · push_cast
    ring

lemma actual_tilt_variance_summable {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    Summable (fun n:ℕ => ((n:ℝ)-harmonicTiltMean Y ρ)^2*tiltedMass Y ρ n) := by
  have hs := Complex.hasSum_re (actual_tilt_centered_square_hasSum hη hzero Y hY ρ hρ hρR)
  simpa only [Complex.ofReal_re] using hs.summable

lemma actual_tilt_variance_complex {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    (tiltedVariance Y ρ:ℂ)=
      ((ρ:ℂ)*deriv (harmonicPGF Y) ρ+(ρ:ℂ)^2*deriv (deriv (harmonicPGF Y)) ρ)/harmonicPGF Y ρ-
        (harmonicTiltMean Y ρ:ℂ)^2 := by
  exact (Complex.hasSum_ofReal.mpr (actual_tilt_variance_summable hη hzero Y hY ρ hρ hρR).hasSum).unique
    (actual_tilt_centered_square_hasSum hη hzero Y hY ρ hρ hρR)

end WP.V5.FoundationsTiltedSaddleProof
