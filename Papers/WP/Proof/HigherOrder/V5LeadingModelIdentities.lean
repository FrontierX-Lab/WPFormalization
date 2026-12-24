import Papers.WP.Proof.HigherOrder.V5LeadingZeroFactors
import Papers.WP.Proof.Volumes.LeadingNormalization
import Papers.WP.Proof.Analysis.BoundaryNormalization
import Papers.WP.Proof.Analysis.ParameterODE

/-! All exact leading-volume normalizations, including the two actual
continuous zero-index factors. No asymptotic volume estimate is used. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

theorem leading_model_identification_proved :
    (∀ Y ∈ Ico (0:ℝ) y₀, r Y = 2*Delta Y ∧
      A Y*a Y*r Y = action Y/Real.sqrt (Delta Y) ∧
      r Y*A Y*Theta Y = varpi Y^2 ∧ Z Y = Real.sqrt 2*action Y) ∧
    varpi 0 = 1 ∧
    (∀ h : ℝ, 0 < h →
      ContinuousWithinAt (fun k : ℝ => if k = 0 then 1 else
        Real.rpow (k/(Real.exp 1*XR (densityY (2*k/h)))) k) (Ici 0) 0 ∧
      ContinuousWithinAt (fun k : ℝ => if k = 0 then 1 else
        Real.sqrt (k/(h*euler Psi (XR (densityY (2*k/h)))))) (Ici 0) 0) ∧
    (∀ g k : ℕ, 2 ≤ g → leadingVolume g (k+1) =
      (2*Real.pi^2)^(dimension g (k+1))*(k.factorial:ℝ)*extractionQ g 1 k) ∧
    (∀ g : ℕ, 2 ≤ g → leadingVolume g 0 =
      Real.Gamma (2*(g:ℝ)-2)*(4*Real.pi^2)^(2*g-3)/Real.sqrt (Real.pi*g)) := by
  refine ⟨?_, Analysis.varpi_zero_value, leading_zero_index_factors_continuous, ?_, ?_⟩
  · intro Y hY
    have hAr := Analysis.J_sub_XR_eq_Aar Y hY
    have hJ := J_action_identity Y hY
    have hr := r_pos Y hY
    have hA := Analysis.marked_A_pos Y ⟨hY.1, hY.2.le⟩
    have hΘ := Analysis.marked_Theta_pos Y ⟨hY.1, hY.2.le⟩
    refine ⟨(WP.stationary_root_proof Y hY).2.2.2, ?_, ?_, (kernel_action_moments Y hY).2.2⟩
    · rw [hJ] at hAr
      linarith
    · have he := congrArg (fun z : ℝ => z^2) (Analysis.marked_amplitude_one_eq_varpi Y hY)
      simp only [Real.rpow_eq_pow] at he
      rw [←Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hr.le,
        Real.sq_sqrt (mul_pos hA hΘ).le] at he
      convert he using 1
      ring
  · intro g k hg
    exact leadingVolume_succ_extractionQ g k (by omega)
  · intro g _hg
    simp only [leadingVolume, ite_true]

end WP.HigherOrder.V5
