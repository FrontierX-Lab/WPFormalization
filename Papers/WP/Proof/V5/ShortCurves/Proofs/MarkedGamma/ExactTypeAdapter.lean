import Papers.WP.Proof.V5.ShortCurves.Proofs.MarkedGamma.Complete
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

/-! The public full type is preserved. Import of the compatibility statement
module is only for the independently checked source head and can be redirected
to AuxiliaryDefinitions when integrating the public proof body. -/

noncomputable section
namespace WP.V5.Stage1.ShortMarkedGamma
open Set

theorem marked_gamma_all_stable_exactTypeAdapter (P : WP.PsiTheory) (p : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, WP.Stable g p →
      ∀ Y ∈ Ico (0 : ℝ) WP.y₀,
        c * WP.V5.Task2.ShortCurves.markedGammaScale g p Y ≤
          WP.markedF P g p (WP.XR Y) ∧
        WP.markedF P g p (WP.XR Y) ≤
          C * WP.V5.Task2.ShortCurves.markedGammaScale g p Y := by
  exact marked_gamma_all_stable_proved P p

end WP.V5.Stage1.ShortMarkedGamma
