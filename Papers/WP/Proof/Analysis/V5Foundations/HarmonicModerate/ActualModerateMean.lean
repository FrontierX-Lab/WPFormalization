import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualSourceTiltedSaddle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
/-! Uniform mean derivatives for the actual tilted harmonic family. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open WP WP.Analysis WP.V5.Task2.Foundations WP.V5.FoundationsTiltedSaddleProof Set

lemma actual_tilt_mean_at_one (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) :
    harmonicTiltMean Y 1=3/2 := by
  unfold harmonicTiltMean
  simp only [Complex.ofReal_one]
  rw [harmonicPGF_deriv_one Y hY,harmonicPGF_one Y hY]
  norm_num

lemma actual_moderate_mean_profile :
    ∃ c B:ℝ,0 < c ∧ 0 < B ∧ ∀Y∈Icc (0:ℝ) y₀,
      harmonicTiltMean Y 1=3/2 ∧ ∀ρ∈Icc (1/2:ℝ) 1,
        HasDerivAt (harmonicTiltMean Y) (deriv (harmonicTiltMean Y) ρ) ρ ∧
        c ≤ deriv (harmonicTiltMean Y) ρ ∧ deriv (harmonicTiltMean Y) ρ ≤ B := by
  obtain ⟨R,hR,hProfile⟩ := actual_tilt_moment_profile
  obtain ⟨c,B,M,D3,D4,hc,hB,hM,hD3,hD4,hP⟩ := hProfile (1/2) (by norm_num)
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  refine ⟨c,2*B,hc,by positivity,?_⟩
  intro Y hY
  refine ⟨actual_tilt_mean_at_one Y hY,?_⟩
  intro ρ hρ
  have hρp : 0 < ρ := by linarith [hρ.1]
  have hρR : ρ < 1+η := by linarith [hρ.2]
  have hT := hP Y hY ρ ⟨hρ.1,hρ.2.trans_lt hR⟩
  have hvlo := hT.2.2.1
  have hvhi := hT.2.2.2.1
  have hvs := actual_tilt_variance_eq_slope hη hzero Y hY ρ hρp hρR
  have hd : 0 < deriv (harmonicTiltMean Y) ρ := by nlinarith
  refine ⟨(actual_tilt_mean_hasDerivAt hη hzero Y hY ρ hρp hρR).differentiableAt.hasDerivAt,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) hd.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hρ.1) hd.le]

end WP.V5.FoundationsModerateCentralProof
