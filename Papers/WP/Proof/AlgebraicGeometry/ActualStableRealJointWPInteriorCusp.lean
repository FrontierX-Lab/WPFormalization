import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRegularFrame

/-! Test against arbitrary complementary forms in compact regions of a chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace SmoothCurves.Metrics
variable {hr} (M : Metrics hr) (H : Height hr)

open ContinuousAlternatingMap

theorem interior_cusp (i : Idx) {p : V} (hp : p ∈ smoothOpen hr i) :
    M.Cusp 0 H i p := by
  let α := (M.connections.potential 0).form i
  let A := ContinuousLinearMap.id ℝ V
  let b (x : V) := ‖A‖ + ‖extDeriv α x‖ + ‖fderiv ℝ (H.value i) x‖ + ‖α x‖
  have e := (smooth_open hr i).mem_nhds hp
  have hu := ((M.connections.potential 0).smooth i).contDiffAt e
  have hd : ContinuousAt (extDeriv α) p :=
    (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
      (hu.continuousAt_fderiv (by simp))
  have hb : ContinuousAt b p := ((continuousAt_const.add hd.norm).add
    (((H.smooth i).contDiffAt e).continuousAt_fderiv (by simp)).norm).add hu.continuousAt.norm
  obtain ⟨r, hr₀, hs⟩ := Metric.mem_nhds_iff.mp
    (hb.eventually (gt_mem_nhds (lt_add_one (b p))))
  refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr₀, id, injOn_id _, ?_,
    differentiableOn_id, b p + 1, by unfold b; positivity, ?_⟩
  · rw [image_id]
    exact Metric.isBounded_ball.subset inter_subset_left
  intro x hx
  have hl : b x ≤ b p + 1 := le_of_lt (hs hx.1)
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fderiv_id]
    change |LinearMap.det (LinearMap.id : V →ₗ[ℝ] V)| *
      |LinearMap.det (LinearMap.id : V →ₗ[ℝ] V)| = _
    rw [LinearMap.det_id, abs_one, mul_one]
  · exact (show ‖A‖ ≤ b x by
      unfold b
      linarith [norm_nonneg (extDeriv α x), norm_nonneg (fderiv ℝ (H.value i) x),
        norm_nonneg (α x)]).trans hl
  · change ‖M.connections.curvature 0 i x‖ ≤ _
    rw [← M.connections.derivative 0 i hx.2]
    change ‖extDeriv α x‖ ≤ _
    apply le_trans _ hl
    unfold b
    linarith [norm_nonneg A, norm_nonneg (fderiv ℝ (H.value i) x), norm_nonneg (α x)]
  · change ‖fderiv ℝ (H.value i) x‖ ≤ _
    apply le_trans _ hl
    unfold b
    linarith [norm_nonneg A, norm_nonneg (extDeriv α x), norm_nonneg (α x)]
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ ‖A‖ + ‖extDeriv α x‖ +
    ‖fderiv ℝ (H.value i) x‖)).trans hl

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
