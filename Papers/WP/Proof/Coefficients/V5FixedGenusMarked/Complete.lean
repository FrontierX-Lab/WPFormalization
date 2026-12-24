import Papers.WP.Proof.Coefficients.V5FixedGenusMarked.Normalization
import Papers.WP.Proof.Volumes.FixedGenusCuspLeading

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusMarked
open Filter WP.External WP.Task2.CoefficientsWindows
open scoped Topology

/-- The paper's own marked-coefficient consequence of the separately registered
fixed-genus Manin--Zograf cusp-volume asymptotic. No uniformity in g or p is used. -/
theorem fixed_genus_stable_marked_coefficients_proved (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hs : Stable g p)
    (hα : 0 < (5 * (g : ℝ) - 5) / 2 + p) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun j : ℕ =>
        fixedGenusMarkedCoefficient P G g p j * xCritical^j /
          Real.rpow ((j : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2 + p - 1)) atTop (𝓝 C) := by
  have _ := hα
  obtain ⟨B, hB, hlim⟩ := WP.FixedGenus.fixed_genus_cusp_positive_leading P G g
  have hshift := hlim.comp (tendsto_add_atTop_nat p)
  have hprod := ((hshift.mul (factorial_ratio_tendsto p)).mul
    (shifted_power_ratio_tendsto p ((5 * (g : ℝ) - 7) / 2))).div_const (xCritical^p)
  refine ⟨B / xCritical^p, div_pos hB (pow_pos Analysis.xCritical_pos_parameter p), ?_⟩
  simpa only [Function.comp_def, mul_one, ← marked_normalization_identity P G g p _ hs] using hprod

end WP.V5.Stage1.FixedGenusMarked
