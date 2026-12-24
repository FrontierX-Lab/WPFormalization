import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltCharacteristic
/-! True two-atom minorization supplies a Gaussian norm bound. This bound
is proved directly and does not assume a local-limit estimate. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma centeredTilt_norm_real (Y ρ t:ℝ) :
    ‖centeredTilt Y ρ t‖=‖tiltedPGF Y ρ (Complex.exp ((t:ℂ)*Complex.I))‖ := by
  unfold centeredTilt
  rw [norm_mul]
  have he : ‖Complex.exp (-(harmonicTiltMean Y ρ:ℂ)*(t:ℂ)*Complex.I)‖=1 := by
    rw [Complex.norm_exp]
    norm_num [Complex.mul_re,Complex.mul_im]
  rw [he,one_mul]

lemma unit_pair_quadratic_loss (t:ℝ) (ht:|t| ≤ 1) :
    ‖1+Complex.exp ((t:ℂ)*Complex.I)‖ ≤ 2-t^2/8 := by
  have hcos := WP.V5.FoundationsHarmonicGaussianProof.real_cosine_fourth_bound t
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
  have ht4 : |t|^4 ≤ t^2 := by nlinarith [sq_abs t,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
  have hupper : Real.cos t ≤ 1-t^2/3 := by have hh := (abs_le.mp hcos).2;nlinarith
  have hnorm : ‖1+Complex.exp ((t:ℂ)*Complex.I)‖^2=2+2*Real.cos t := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  apply (sq_le_sq₀ (norm_nonneg _) (by nlinarith [sq_nonneg t] : (0:ℝ) ≤ 2-t^2/8)).mp
  nlinarith [sq_nonneg (t^2)]

lemma actual_tilt_gaussian_norm {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (c:ℝ) (hc:0 ≤ c) (h0:c ≤ tiltedMass Y ρ 0) (h1:c ≤ tiltedMass Y ρ 1)
    (t:ℝ) (ht:|t| ≤ 1) : ‖centeredTilt Y ρ t‖ ≤ Real.exp (-(c/8)*t^2) := by
  have hQ := actual_tilt_law hη hzero Y hY ρ hρ hρR
  have hz : ‖Complex.exp ((t:ℂ)*Complex.I)‖=1 := Complex.norm_exp_ofReal_mul_I t
  have hv := actual_tilt_hasSum hη hzero Y hY ρ hρ hρR (Complex.exp ((t:ℂ)*Complex.I)) hz.le
  have hb := probability_power_series_minorization (tiltedMass Y ρ) (fun n => (hQ.1 n).le)
    hQ.2 _ _ hz hv c hc h0 h1
  rw [centeredTilt_norm_real]
  have hloss := unit_pair_quadratic_loss t ht
  have hmul := mul_le_mul_of_nonneg_left hloss hc
  have he := Real.add_one_le_exp (-(c/8)*t^2)
  nlinarith

end WP.V5.FoundationsTiltedSaddleProof
