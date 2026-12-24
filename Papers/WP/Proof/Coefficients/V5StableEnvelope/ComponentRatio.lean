import Papers.WP.Proof.Marked.AllMarkingGammaEnvelope

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableEnvelope
open Set WP.TightSeparating

/-- An exact de-normalization identity for the original Phi and original W.
The Gamma scale and physical model are the existing actual definitions. -/
lemma marked_component_ratio (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) :
    markedF P g p (XR Y) / componentScale g p Y =
      W P g p Y / WGammaScale (complexity g p) Y := by
  let k := Real.sqrt (A Y * Theta Y) / Real.sqrt Real.pi
  have hk : 0 < k := by
    dsimp only [k]
    exact div_pos (Real.sqrt_pos.mpr (mul_pos
      (Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩)
      (Analysis.marked_Theta_pos Y ⟨hY.1,hY.2.le⟩)))
        (Real.sqrt_pos.mpr Real.pi_pos)
  have hG := WGammaScale_pos (complexity g p)
    (by unfold Stable complexity at *;omega) Y ⟨hY.1,hY.2.le⟩
  have hM := componentScale_pos g p hs Y hY
  have hN := normalizedMarkedModel_pos g p hs Y ⟨hY.1,hY.2.le⟩
  have hscale := normalizedMarkedModel_gamma_scale g p hs Y ⟨hY.1,hY.2.le⟩
  have hmodel := markedModel_eq_componentScale g p hs Y
  have hrel := markedF_div_model_eq_normalized P g p hs Y hY
  change (4 : ℝ)^g * normalizedMarkedModel g p Y =
    WGammaScale (complexity g p) Y * k at hscale
  change markedModel g p Y = componentScale g p Y * k at hmodel
  calc
    _ = (markedF P g p (XR Y) / markedModel g p Y) * k := by
      rw [hmodel]
      field_simp
    _ = (normalized P g (List.replicate p 0) Y / normalizedMarkedModel g p Y) * k := by
      rw [hrel]
    _ = ((4 : ℝ)^g * normalized P g (List.replicate p 0) Y) /
        ((4 : ℝ)^g * normalizedMarkedModel g p Y) * k := by
      field_simp
    _ = W P g p Y / (WGammaScale (complexity g p) Y * k) * k := by
      rw [hscale]
      rfl
    _ = _ := by field_simp

end WP.V5.Stage1.StableEnvelope
