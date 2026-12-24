import Papers.WP.Proof.V5.ShortCurves.Proofs.ZeroDensity.Core
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortZeroDensity
open Set Filter MeasureTheory WP.External
open scoped Topology

theorem mz_zero_density_uniform_cusp_ratio_exactTypeAdapter
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / g) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop, ∀ j : ℕ, j ≤ n g →
      |cuspVolume G g (j + 1) / (8 * Real.pi ^ 2 * g * cuspVolume G g j) - 1| ≤ ε := by
  exact mz_zero_density_uniform_cusp_ratio_proved G n hn

end WP.V5.Stage1.ShortZeroDensity
