import Papers.WP.Proof.HigherOrder.V5ExtractionAmplitudeDifferential
import Papers.WP.Proof.Statements.ExtractionFactorization
import Papers.WP.Proof.Analysis.RatioSaddleCurvature

/-! The exact CE1 model factorization and both physical Euler identities,
including the zero parameter, before any coefficient asymptotic estimate. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

theorem extraction_factorization_complete_proved (g p : ℕ) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    markedModel g p Y = markedModel g p 0*
      Real.exp ((complexity g p:ℝ)*extractionS (XR Y))*extractionB p (XR Y) ∧
    euler extractionS (XR Y) = Psi (XR Y) ∧
    euler (fun x => Real.log (extractionB p x)) (XR Y) = transportBeta p Y*Psi (XR Y) := by
  refine ⟨WP.extraction_factorization g p Y hY, ?_, ?_⟩
  · by_cases hzero : Y = 0
    · subst Y
      simp only [XR_zero, euler, zero_mul, Analysis.Psi_zero_value]
    · have hpos : 0 < Y := lt_of_le_of_ne hY.1 (Ne.symm hzero)
      have hx : XR Y ∈ Ioo (0 : ℝ) xCritical := by
        refine ⟨?_, ?_⟩
        · simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hpos
        · exact XR_strictMonoOn hY.2.le (by simp) hY.2
      exact Analysis.extractionS_euler_eq_Psi (XR Y) hx
  · by_cases hzero : Y = 0
    · subst Y
      simp only [XR_zero, euler, zero_mul, Analysis.Psi_zero_value, mul_zero]
    · have hpos : 0 < Y := lt_of_le_of_ne hY.1 (Ne.symm hzero)
      rw [euler, (log_extractionB_hasDerivAt_parameter p Y ⟨hpos, hY.2⟩).deriv]
      calc
        _ = (XR Y/a Y)/(A Y*r Y)*transportBeta p Y := by
          simp only [div_eq_mul_inv]
          ring
        _ = transportBeta p Y*Psi (XR Y) := by
          rw [Analysis.ratioSaddle_x_over_a Y hY]
          field_simp [(Analysis.marked_A_pos Y ⟨hY.1, hY.2.le⟩).ne', (r_pos Y hY).ne']

end WP.HigherOrder.V5
