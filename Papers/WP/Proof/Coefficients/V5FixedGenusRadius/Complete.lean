import Papers.WP.Proof.Coefficients.V5FixedGenusRadius.RatioTest

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.MarkedRadius
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.FixedGenusTails
open scoped Topology

/-- The EXACT original complete fixed-genus marked-radius head, now proved.
All natural g,p, all unstable prefixes, both convergence/nonconvergence
clauses and analyticity of the SAME actual geometric series are retained. -/
theorem fixed_genus_marked_radius_proved (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) :
    (∀ z : ℂ, ‖z‖<xCritical →
      Summable (fun j : ℕ => (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j)) ∧
    (∀ x : ℝ, xCritical<x →
      ¬ Summable (fun j : ℕ => fixedGenusMarkedCoefficient P G g p j*x^j)) ∧
    AnalyticOnNhd ℂ
      (fun z : ℂ => ∑' j : ℕ, (fixedGenusMarkedCoefficient P G g p j : ℂ)*z^j)
      (Metric.ball 0 xCritical) := by
  obtain ⟨B,hB,hTail⟩ := fixed_genus_all_markings_common_constant P G g
  refine ⟨fun z hz => (actual_series_hasSum P G g p z hz).summable,?_,actual_series_analytic P G g p⟩
  intro x hx
  exact nonsummable_beyond_of_power_tail (fixedGenusMarkedCoefficient P G g p) xCritical
    ((5*(g : ℝ)-5)/2+p-1) (B/xCritical^p) Analysis.xCritical_pos_parameter
    (div_pos hB (pow_pos Analysis.xCritical_pos_parameter p)) (hTail p) x hx

end WP.V5.Stage1.MarkedRadius
