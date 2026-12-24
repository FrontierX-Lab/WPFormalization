import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualTiltLogNormalizer
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.UniformTiltRate
/-! The actual source saddle and its quadratic rate bound are constructed
uniformly near the mean, for every closed deformation parameter. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open WP WP.Analysis WP.V5.Task2.Foundations WP.V5.FoundationsTiltedSaddleProof Set

lemma actual_uniform_moderate_saddle :
    ∃ c₀ B C:ℝ,0 < c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 < C ∧
      ∀Y∈Icc (0:ℝ) y₀,∀q:ℝ,0 ≤ 3/2-q → 3/2-q ≤ c₀ →
        ∃ρ∈Icc (1/2:ℝ) 1,harmonicTiltMean Y ρ=q ∧ tiltedVariance Y ρ ≤ B ∧
          -C*(3/2-q)^2 ≤ Real.log (tiltedNormalizer Y ρ)-q*Real.log ρ := by
  obtain ⟨c,B,hc,hB,hProfile⟩ := actual_moderate_mean_profile
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  let c₀ := min (1/2:ℝ) (c/4)
  let C := 2*B/c^2
  have hc₀ : 0 < c₀ := by dsimp [c₀];positivity
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨c₀,B,C,hc₀,by have he := min_le_left (1/2:ℝ) (c/4);dsimp [c₀];linarith,hB,hC,?_⟩
  intro Y hY q hqlo hqhi
  have hP := hProfile Y hY
  have hd := fun t ht => (hP.2 t ht).1
  have hlo := fun t ht => (hP.2 t ht).2.1
  have hhi := fun t ht => (hP.2 t ht).2.2
  obtain ⟨ρ,hρ,hEq,hDist,hChord⟩ := uniform_mean_saddle (harmonicTiltMean Y) c B q hc hd hlo hhi
    (by rw [hP.1];have he := hqhi.trans (min_le_right (1/2:ℝ) (c/4));linarith)
    (by rw [hP.1];linarith)
  have hρp : 0 < ρ := by linarith [hρ.1]
  have hρR : ρ < 1+η := by linarith [hρ.2]
  refine ⟨ρ,hρ,hEq,?_,?_⟩
  · have he := actual_tilt_variance_eq_slope hη hzero Y hY ρ hρp hρR
    have hSlope := hP.2 ρ hρ
    have hdp : 0 ≤ deriv (harmonicTiltMean Y) ρ := hc.le.trans hSlope.2.1
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) hdp]
  · have hL1 : Real.log (tiltedNormalizer Y 1)=0 := by rw [actual_tilt_normalizer_at_one Y hY,Real.log_one]
    have hRate := uniform_tilt_rate_lower (harmonicTiltMean Y) (fun t => Real.log (tiltedNormalizer Y t))
      ρ q B hρ hB hL1
      (fun t ht => actual_log_normalizer_hasDerivAt hη hzero Y hY t
        (by linarith [ht.1,hρ.1]) (by linarith [ht.2])) hChord
    rw [hP.1] at hDist
    have hδ : 0 ≤ 1-ρ := sub_nonneg.mpr hρ.2
    have hsq := (sq_le_sq₀ (mul_nonneg hc.le hδ) hqlo).mpr hDist
    have hquad : (1-ρ)^2 ≤ (3/2-q)^2/c^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
      nlinarith [hsq]
    have hCost := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2*B)
    calc
      -C*(3/2-q)^2 = -(2*B*((3/2-q)^2/c^2)) := by dsimp [C];ring
      _ ≤ -(2*B)*(1-ρ)^2 := by nlinarith [hCost]
      _ ≤ _ := hRate

end WP.V5.FoundationsModerateCentralProof
