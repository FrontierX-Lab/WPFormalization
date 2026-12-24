import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.UniformMeanSaddle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! A literal quadratic log-rate bound follows by two applications of the
ordinary mean-value bound. No rate-function result is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open Set

lemma uniform_tilt_rate_lower (μ L:ℝ→ℝ) (ρ q B:ℝ) (hρ:ρ∈Icc (1/2:ℝ) 1)
    (hB:0 < B) (hL1:L 1=0)
    (hDL:∀t∈Icc ρ 1,HasDerivAt L (μ t/t) t)
    (hMean:∀t∈Icc ρ 1,0 ≤ μ t-q ∧ μ t-q ≤ B*(t-ρ)) :
    -(2*B)*(1-ρ)^2 ≤ L ρ-q*Real.log ρ := by
  let ψ : ℝ→ℝ := fun t => L t-q*Real.log t
  have hD (t:ℝ) (ht:t∈Icc ρ 1) : HasDerivAt ψ ((μ t-q)/t) t := by
    have htp : 0 < t := by linarith [ht.1,hρ.1]
    convert (hDL t ht).sub ((Real.hasDerivAt_log htp.ne').const_mul q) using 1
    field_simp
  have hBound (t:ℝ) (ht:t∈Ico ρ 1) : ‖(μ t-q)/t‖ ≤ 2*B*(1-ρ) := by
    have htfull : t∈Icc ρ 1 := ⟨ht.1,ht.2.le⟩
    have htp : 0 < t := by linarith [ht.1,hρ.1]
    have hM := hMean t htfull
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hM.1 htp.le)]
    apply (div_le_iff₀ htp).mpr
    have hδ : 0 ≤ 1-ρ := sub_nonneg.mpr hρ.2
    have hT : B*(t-ρ) ≤ B*(1-ρ) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB.le
    have hF : B*(1-ρ) ≤ (2*B*(1-ρ))*t := by
      nlinarith [mul_nonneg (mul_nonneg hB.le hδ) (by linarith [ht.1,hρ.1] : 0 ≤ 2*t-1)]
    exact hM.2.trans (hT.trans hF)
  have hError := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hD t ht).hasDerivWithinAt) hBound 1 ⟨hρ.2,le_rfl⟩
  have hψ1 : ψ 1=0 := by simp only [ψ,hL1,Real.log_one,mul_zero,sub_zero]
  rw [hψ1,zero_sub,Real.norm_eq_abs,abs_neg] at hError
  have hLower := (abs_le.mp hError).1
  change -(2*B*(1-ρ)*(1-ρ)) ≤ L ρ-q*Real.log ρ at hLower
  nlinarith [hLower]

end WP.V5.FoundationsModerateCentralProof
