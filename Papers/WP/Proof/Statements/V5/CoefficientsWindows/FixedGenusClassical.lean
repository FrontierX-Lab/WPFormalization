import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusDefinitions
import Papers.WP.Proof.Coefficients.V5FixedGenusMarked.Complete
import Papers.WP.Proof.Coefficients.V5FixedGenusMarked.Identification

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Set Filter Asymptotics WP.External
open scoped Topology

-- Proposed ID: v5:eq:cusp-fixed-genus-coefficients.
/-- The derivative factorial contributes exactly the p-power of the cusp index. -/
theorem fixed_genus_stable_marked_coefficients (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hs : Stable g p)
    (hα : 0<(5*(g : ℝ)-5)/2+p) :
    ∃ C : ℝ, 0<C ∧
      Tendsto (fun j : ℕ =>
        fixedGenusMarkedCoefficient P G g p j*xCritical^j /
          Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1)) atTop (𝓝 C) := by
  exact WP.V5.Stage1.FixedGenusMarked.fixed_genus_stable_marked_coefficients_proved P G g p hs hα


end WP.Task2.CoefficientsWindows
