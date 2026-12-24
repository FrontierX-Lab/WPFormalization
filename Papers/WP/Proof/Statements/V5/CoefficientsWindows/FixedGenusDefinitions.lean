import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusPrimitiveDefinitions
import Papers.WP.Proof.Coefficients.V5FixedGenusRadius.Complete

/-! Original public import owner, with all data reexported from the exact
primitive split and the formerly pending radius head now genuinely proved. -/
set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Set Filter Asymptotics WP.External
open scoped Topology

/-- This convergence/nonconvergence formulation states the exact radius x_c,
including all fixed derivative orders. It does not assert endpoint convergence
for positive-genus stable series, nor any growing-genus uniformity. -/
theorem fixed_genus_marked_radius (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) :
    (∀ z : ℂ, ‖z‖<xCritical →
      Summable (fun j : ℕ => (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j)) ∧
    (∀ x : ℝ, xCritical<x →
      ¬ Summable (fun j : ℕ => fixedGenusMarkedCoefficient P G g p j*x^j)) ∧
    AnalyticOnNhd ℂ
      (fun z : ℂ => ∑' j : ℕ, (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j)
      (Metric.ball 0 xCritical) := by
  exact WP.V5.Stage1.MarkedRadius.fixed_genus_marked_radius_proved P G g p

end WP.Task2.CoefficientsWindows
