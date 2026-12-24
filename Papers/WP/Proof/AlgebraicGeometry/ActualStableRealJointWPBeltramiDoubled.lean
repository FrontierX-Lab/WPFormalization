import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiProper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiReflect

/-! Interior and exterior Beltrami equations for the doubled map. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {H : ℂ → ℂ} {u : ↥𝔻₀ ≃ₜ ↥𝔻₀}
    (hu : ∀ z : ↥𝔻₀, H z.val = (u z).val) (h₀ : H 0 = 0)

theorem double_in {z : ℂ} (hz : ‖z‖ < 1) : double H =ᶠ[𝓝 z] H := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hz)] with w hw
  exact ite_eq_left hw

theorem double_out {z : ℂ} (hz : 1 < ‖z‖) :
    double H =ᶠ[𝓝 z] turn ∘ H ∘ turn := by
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hz)] with w hw
  exact ite_eq_right (not_lt.mpr (le_of_lt hw))

include hu h₀ in
theorem double_smooth (h : ∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 H z)
    (z : ℂ) (hz : ‖z‖ ≠ 1) : ContDiffAt ℝ 1 (double H) z := by
  rcases hz.lt_or_gt with k|k
  · exact (h z (mem_ball_zero_iff.mpr k)).congr_of_eventuallyEq (double_in k)
  apply ContDiffAt.congr_of_eventuallyEq _ (double_out k)
  exact (turn_smooth (away hu h₀ k)).comp z
    ((h _ (turn_small k)).comp z (turn_smooth (norm_pos_iff.mp (zero_lt_one.trans k))))

include hu h₀ in
theorem double_equation (h : ∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 H z)
    {μ : Coeff} (he : ∀ᵐ z, z ∈ 𝔻₀ → dbar H z = μ z * dz H z) :
    ∀ᵐ z, dbar (double H) z = reflect μ z * dz (double H) z := by
  filter_upwards [ae_norm_ne 1, he, reflecting he, reflect_ae μ] with z hz hi ho hr
  rw [hr]
  rcases hz.lt_or_gt with k|k
  · rw [ite_eq_left k, dz, dbar, (double_in (H := H) k).fderiv_eq]
    exact hi (mem_ball_zero_iff.mpr k)
  rw [ite_eq_right k.not_gt, dz, dbar, (double_out (H := H) k).fderiv_eq]
  exact turn_equation (norm_pos_iff.mp (zero_lt_one.trans k)) (away hu h₀ k)
    ((h _ (turn_small k)).differentiableAt one_ne_zero) (ho (turn_small k))

end WP.Analysis.PlanarRegularity.Beltrami
