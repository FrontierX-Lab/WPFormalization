import Papers.WP.Proof.Coefficients.V5StableEnvelope.PositiveMarking
import Papers.WP.Proof.V5.ShortCurves.Proofs.MarkedGamma.Complete

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableEnvelope
open Set WP.TightSeparating

/-- Include the stable unmarked branch using the separately proved actual
closed-kappa positivity consequence. The constant is still fixed before p. -/
theorem all_stable_component_envelope (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, Stable g p →
      ∀ Y ∈ Ico (0 : ℝ) y₀,
        markedF P g p (XR Y) ≤ C * componentScale g p Y := by
  obtain ⟨C,hC,hpositive⟩ := all_positive_marking_component_envelope P
  obtain ⟨_c,D,_hc,hD,hzero⟩ := ShortMarkedGamma.unmarked_scale_sandwich_all_stable P
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro g p hs Y hY
  have hscale := (componentScale_pos g p hs Y hY).le
  by_cases hp : p = 0
  · subst p
    exact (hzero g hs Y hY).2.trans
      (mul_le_mul_of_nonneg_right (by linarith : D ≤ C+D) hscale)
  · exact (hpositive g p (by omega) hs Y hY).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+D) hscale)

end WP.V5.Stage1.StableEnvelope
