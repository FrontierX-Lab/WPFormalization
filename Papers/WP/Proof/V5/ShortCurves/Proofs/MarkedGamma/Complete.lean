import Papers.WP.Proof.V5.ShortCurves.Proofs.MarkedGamma.Prefactor
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

/-! The original H.7 profile, with the positive stable natural complexity in
the integer exponent. Both unmarked and marked cases use the literal Phi
functions, not an extra comparison or existence field. -/

noncomputable section
namespace WP.V5.Stage1.ShortMarkedGamma
open Set WP.TightSeparating

lemma unmarked_scale_sandwich_all_stable (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, Stable g 0 → ∀ Y ∈ Ico (0 : ℝ) y₀,
      c * componentScale g 0 Y ≤ markedF P g 0 (XR Y) ∧
      markedF P g 0 (XR Y) ≤ C * componentScale g 0 Y := by
  obtain ⟨a,b,ha,hb,hmodel⟩ := unmarked_model_sandwich_all_stable P
  obtain ⟨c,C,hc,hC,hkernel⟩ := kernel_scale_factor_bounds
  refine ⟨a*c,b*C,mul_pos ha hc,mul_pos hb hC,?_⟩
  intro g hs Y hY
  have he := markedModel_eq_componentScale g 0 hs Y
  have hm := componentScale_pos g 0 hs Y hY
  have hh := hmodel g hs Y hY
  have hk := hkernel Y ⟨hY.1,hY.2.le⟩
  rw [he] at hh
  constructor
  · have hl := mul_le_mul_of_nonneg_left hk.1 (mul_pos ha hm).le
    nlinarith only [hl,hh.1]
  · have hu := mul_le_mul_of_nonneg_left hk.2 (mul_pos hb hm).le
    nlinarith only [hu,hh.2]

lemma gammaScale_eq_componentScale (g p : ℕ) (Y : ℝ) :
    Task2.ShortCurves.markedGammaScale g p Y = componentScale g p Y := by
  simp only [Task2.ShortCurves.markedGammaScale, componentScale,
    zpow_neg, zpow_natCast, inv_pow, Real.rpow_eq_pow]

/-- Complete original bound, with constants fixed before every stable genus
and every parameter, and with the original p=0 branch included. -/
theorem marked_gamma_all_stable_proved (P : PsiTheory) (p : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, Stable g p →
      ∀ Y ∈ Ico (0 : ℝ) y₀,
        c * Task2.ShortCurves.markedGammaScale g p Y ≤ markedF P g p (XR Y) ∧
        markedF P g p (XR Y) ≤ C * Task2.ShortCurves.markedGammaScale g p Y := by
  simp only [gammaScale_eq_componentScale]
  by_cases hp : p = 0
  · subst p
    exact unmarked_scale_sandwich_all_stable P
  · exact marked_scale_sandwich_all_stable P p (by omega)

end WP.V5.Stage1.ShortMarkedGamma
