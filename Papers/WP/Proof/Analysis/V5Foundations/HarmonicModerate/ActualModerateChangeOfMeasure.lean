import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualTiltLogNormalizer
/-! Exact exponential change of measure for the original harmonic sum law. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open WP WP.Analysis WP.V5.Task2.Foundations WP.V5.FoundationsTiltedSaddleProof Set

lemma actual_sum_mass_change_of_measure {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) (h m:ℕ) :
    harmonicSumMass Y h m=
      Real.exp ((h:ℝ)*Real.log (tiltedNormalizer Y ρ)-(m:ℝ)*Real.log ρ)*tiltedSumMass Y ρ h m := by
  have hZ := actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.le hρR
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log hZ,Real.exp_nat_mul,Real.exp_log hρ,
    tiltedSumMass_eq_original]
  simp only [inv_pow]
  field_simp

lemma moderate_rate_rescaling (h:ℕ) (hh:0 < h) (m:ℕ) (C L ρ:ℝ)
    (hRate:-C*(3/2-(m:ℝ)/(h:ℝ))^2 ≤ L-((m:ℝ)/(h:ℝ))*Real.log ρ) :
    -C*(3*(h:ℝ)/2-(m:ℝ))^2/(h:ℝ) ≤ (h:ℝ)*L-(m:ℝ)*Real.log ρ := by
  have hhp : (0:ℝ) < h := by exact_mod_cast hh
  calc
    _ = (h:ℝ)*(-C*(3/2-(m:ℝ)/(h:ℝ))^2) := by field_simp
    _ ≤ (h:ℝ)*(L-((m:ℝ)/(h:ℝ))*Real.log ρ) := mul_le_mul_of_nonneg_left hRate hhp.le
    _ = _ := by field_simp

end WP.V5.FoundationsModerateCentralProof
