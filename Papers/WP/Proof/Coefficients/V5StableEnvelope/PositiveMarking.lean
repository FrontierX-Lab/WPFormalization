import Papers.WP.Proof.Coefficients.V5StableEnvelope.ComponentRatio

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableEnvelope
open Set WP.TightSeparating

/-- Exact source envelope, with one constant for every positive marking count,
every stable genus and the complete open physical interval. -/
theorem all_positive_marking_component_envelope (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
      ∀ Y ∈ Ico (0 : ℝ) y₀,
        markedF P g p (XR Y) ≤ C * componentScale g p Y := by
  obtain ⟨C,hC,hbound⟩ := W_all_marking_gamma_envelope P
  refine ⟨C,hC,?_⟩
  intro g p hp hs Y hY
  have hG := WGammaScale_pos (complexity g p)
    (by unfold Stable complexity at *;omega) Y ⟨hY.1,hY.2.le⟩
  have hM := componentScale_pos g p hs Y hY
  have hW : W P g p Y ≤ C * WGammaScale (complexity g p) Y := by
    simpa only [WGammaScale,mul_div_assoc,mul_assoc] using hbound g p hp hs Y ⟨hY.1,hY.2.le⟩
  have hratio := (div_le_iff₀ hG).mpr hW
  rw [← marked_component_ratio P g p hs Y hY] at hratio
  exact (div_le_iff₀ hM).mp hratio

/-- The original p=1 parent has a matching lower bound, uniformly in genus
and throughout the same entire physical interval. -/
theorem parent_component_lower (P : PsiTheory) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ, Stable g 1 → ∀ Y ∈ Ico (0 : ℝ) y₀,
      c * componentScale g 1 Y ≤ markedF P g 1 (XR Y) := by
  obtain ⟨c,_C,hc,_hC,hbound⟩ := marked_scale_sandwich_all_stable P 1 (by norm_num)
  exact ⟨c,hc,fun g hs Y hY => (hbound g hs Y hY).1⟩

end WP.V5.Stage1.StableEnvelope
