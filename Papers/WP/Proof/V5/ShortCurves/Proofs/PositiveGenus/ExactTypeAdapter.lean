import Papers.WP.Proof.V5.ShortCurves.Proofs.PositiveGenus.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
namespace WP.V5.Stage1.ShortPositiveGenus
open Set

theorem positive_genus_separating_series_exactTypeAdapter (P : WP.PsiTheory) :
    (∀ g : ℕ, 2 ≤ g → ∃ Q : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < WP.xCritical → AnalyticAt ℂ Q z) ∧
      (∀ j : ℕ, 0 ≤ WP.realCoeff Q j ∧ (WP.coeff Q j).im = 0) ∧
      (∀ z : ℂ, ‖z‖ < WP.xCritical →
        WP.RandomGeometry.primitiveSeparatingSeries P g z =
          WP.universalV P z ^ (2 * g - 2) * Q z)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g →
      ∀ Y ∈ Ico (0 : ℝ) WP.y₀,
        (WP.RandomGeometry.primitiveSeparatingSeries P g (WP.XR Y : ℂ)).re /
          WP.markedF P g 1 (WP.XR Y) ≤
          C * WP.a Y * WP.r Y ^ 2 / (g : ℝ)^2) := by
  exact positive_genus_separating_series_proved P

end WP.V5.Stage1.ShortPositiveGenus
