import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltDefinitions
/-! The tilted law is proved from the actual positive harmonic series; it is
not assumed as a probabilistic or saddle-point input. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis Set Filter
open scoped Topology

lemma harmonicPGF_real_axis (Y ρ:ℝ) : (harmonicPGF Y ρ).im=0 := by
  have hr := entire_ofReal_im_zero_of_realCoefficients (barH Y) (barH_differentiable Y)
    (barH_realCoefficients Y) ρ
  simp only [harmonicPGF,Complex.div_im,barH_one_im_zero,hr,zero_mul,mul_zero,sub_zero,zero_div]

lemma harmonicPGF_eq_normalizer (Y ρ:ℝ) : harmonicPGF Y ρ=(tiltedNormalizer Y ρ:ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using harmonicPGF_real_axis Y ρ

lemma actual_tilt_normalizer_pos {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 ≤ ρ) (hρR:ρ < 1+η) :
    0 < tiltedNormalizer Y ρ := by
  have hs := harmonicMass_hasSum_weighted hη hzero Y hY ρ (by rw [abs_of_nonneg hρ];exact hρR)
  have he := hs.summable.le_tsum 0 (fun n _ => mul_nonneg (harmonicMass_pos Y hY n).le (pow_nonneg hρ n))
  rw [hs.tsum_eq] at he
  simp only [pow_zero,mul_one] at he
  exact (harmonicMass_pos Y hY 0).trans_le he

lemma actual_tilt_law {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    (∀m:ℕ,0 < tiltedMass Y ρ m) ∧ HasSum (tiltedMass Y ρ) 1 := by
  have hZ := actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.le hρR
  refine ⟨fun m => div_pos (mul_pos (harmonicMass_pos Y hY m) (pow_pos hρ m)) hZ,?_⟩
  have hs := (harmonicMass_hasSum_weighted hη hzero Y hY ρ
    (by rw [abs_of_pos hρ];exact hρR)).div_const (tiltedNormalizer Y ρ)
  change HasSum (tiltedMass Y ρ) (tiltedNormalizer Y ρ/tiltedNormalizer Y ρ) at hs
  simpa only [div_self hZ.ne'] using hs

lemma actual_tilt_hasSum {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (z:ℂ) (hz:‖z‖ ≤ 1) :
    HasSum (fun m:ℕ => (tiltedMass Y ρ m:ℂ)*z^m) (tiltedPGF Y ρ z) := by
  have hs := hasSum_coeff_on_ball (harmonicPGF Y) (1+η)
    ((harmonicPGF_diffOn hη hzero Y hY).mono Metric.ball_subset_closedBall)
    ((ρ:ℂ)*z) (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
      exact (mul_le_of_le_one_right hρ.le hz).trans_lt hρR)
  have he (m:ℕ) : WP.coeff (harmonicPGF Y) m=(harmonicMass Y m:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using harmonicPGF_realCoefficients Y hY m
  have hh := hs.div_const (harmonicPGF Y ρ)
  change HasSum _ (tiltedPGF Y ρ z) at hh
  convert hh using 1
  ext m
  rw [he,harmonicPGF_eq_normalizer]
  unfold tiltedMass
  push_cast
  ring

lemma actual_tilt_one (Y ρ:ℝ) (hZ:0 < tiltedNormalizer Y ρ) : tiltedPGF Y ρ 1=1 := by
  unfold tiltedPGF
  rw [mul_one,harmonicPGF_eq_normalizer]
  exact div_self (by exact_mod_cast hZ.ne')

end WP.V5.FoundationsTiltedSaddleProof
