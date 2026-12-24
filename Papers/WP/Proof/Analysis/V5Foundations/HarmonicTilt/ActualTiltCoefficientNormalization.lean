import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltCharacteristic
import Papers.WP.Proof.Analysis.HarmonicCentral
/-! Literal coefficient normalization of the same tilted analytic function.
It is not a substitute probability model. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

def tiltedSumMass (Y ρ:ℝ) (h m:ℕ) : ℝ := realCoeff (fun w:ℂ => tiltedPGF Y ρ w^h) m

lemma tiltedSumMass_eq_original (Y ρ:ℝ) (h m:ℕ) :
    tiltedSumMass Y ρ h m=(tiltedNormalizer Y ρ)⁻¹^h*ρ^m*harmonicSumMass Y h m := by
  have he : (fun w:ℂ => tiltedPGF Y ρ w^h)=
      (fun w:ℂ => (((tiltedNormalizer Y ρ)⁻¹^h:ℝ):ℂ)*(harmonicPGF Y ((ρ:ℂ)*w))^h) := by
    funext w
    unfold tiltedPGF
    rw [harmonicPGF_eq_normalizer,div_eq_mul_inv,mul_pow]
    push_cast
    ring
  unfold tiltedSumMass
  rw [he,realCoeff_const_mul]
  have hs := realCoeff_comp_mul_left (fun w:ℂ => harmonicPGF Y w^h) ρ m
  rw [hs]
  unfold harmonicSumMass
  ring

lemma actual_barH_tilt_positive {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    0 < (barH Y ρ).re ∧ (barH Y ρ).re=(barH Y 1).re/tiltedNormalizer Y ρ := by
  have hH : barH Y ρ≠0 := hzero Y hY ρ (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact hρR.le)
  have hZ := actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.le hρR
  have he : harmonicPGF Y ρ*barH Y ρ=barH Y 1 := div_mul_cancel₀ _ hH
  have hre := congrArg Complex.re he
  rw [Complex.mul_re,harmonicPGF_real_axis,zero_mul,sub_zero] at hre
  change tiltedNormalizer Y ρ*(barH Y ρ).re=(barH Y 1).re at hre
  have hid : (barH Y ρ).re=(barH Y 1).re/tiltedNormalizer Y ρ := by
    apply (eq_div_iff hZ.ne').mpr
    nlinarith [hre]
  exact ⟨by rw [hid];exact div_pos (barH_one_re_pos Y hY) hZ,hid⟩

lemma tiltedSumMass_eq_harmonicCoeff {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) (h m:ℕ) :
    tiltedSumMass Y ρ h m=(barH Y ρ).re^h*ρ^m*harmonicCoeff Y h m := by
  rw [tiltedSumMass_eq_original,harmonicSumMass_eq_normalized_coeff Y hY]
  rw [(actual_barH_tilt_positive hη hzero Y hY ρ hρ hρR).2,div_pow]
  simp only [div_eq_mul_inv,inv_pow]
  ring

lemma actual_tiltPGF_diffOn {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    DifferentiableOn ℂ (tiltedPGF Y ρ) (Metric.closedBall 0 1) := by
  intro z hz
  have hnorm : ‖(ρ:ℂ)*z‖ < 1+η := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    have hz1 : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (mul_le_of_le_one_right hρ.le hz1).trans_lt hρR
  have hA := ((harmonicPGF_diffOn hη hzero Y hY).mono Metric.ball_subset_closedBall).analyticAt
    (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hnorm))
  have hmap : DifferentiableAt ℂ (fun w:ℂ => (ρ:ℂ)*w) z := (differentiableAt_const (c := (ρ:ℂ))).mul differentiableAt_id
  exact ((hA.differentiableAt.comp z hmap).div_const _).differentiableWithinAt

end WP.V5.FoundationsTiltedSaddleProof
