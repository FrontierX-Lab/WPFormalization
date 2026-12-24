import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput

/-! An integrable cost for cutting off a connection without raising its curvature to powers. -/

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

variable {hr} (M : Metrics hr) (H : Height hr) (i : Index (families hr))

def cutoffCost (x : V) : ℝ :=
  ‖M.curvature 0 i x‖ + ‖(smoothSlice hr 0).val.val i x‖ +
    ‖fderiv ℝ (H.value i) x‖ ^ 2 + ‖(M.connections.potential 0).form i x‖ ^ 2 +
    ‖(reference hr 0).localForm i x‖ ^ 2

theorem cutoff_estimate {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ y, ‖fderiv ℝ Real.smoothTransition y‖ ≤ C)
    (j : ℕ) {x : V} (hx : x ∈ smoothOpen hr i) :
    ‖((M.connections.potential 0).compactForm H j).val.val i x‖ ≤
      (2 + 2 * C) * M.cutoffCost H i x := by
  let U := M.connections.potential 0
  let B := M.cutoffCost H i x
  have h₁ : ‖M.curvature 0 i x‖ + ‖(smoothSlice hr 0).val.val i x‖ ≤ B := by
    unfold B cutoffCost
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ‖extDeriv (U.difference i) x‖ ≤ B := by
    rw [U.derivative i hx]
    unfold U
    rw [M.connections.derivative 0 i hx]
    exact (norm_sub_le _ _).trans h₁
  have h₃ : ‖fderiv ℝ (H.value i) x‖ * ‖U.difference i x‖ ≤ B := by
    apply (mul_le_mul_of_nonneg_left
      (norm_sub_le (U.form i x) ((reference hr 0).localForm i x)) (norm_nonneg _)).trans
    let a := ‖fderiv ℝ (H.value i) x‖
    let b := ‖U.form i x‖
    let c := ‖(reference hr 0).localForm i x‖
    change a * (b+c) ≤ ‖M.curvature 0 i x‖ + ‖(smoothSlice hr 0).val.val i x‖ +
      a ^ 2 + b ^ 2 + c ^ 2
    nlinarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg b, sq_nonneg c,
      norm_nonneg (M.curvature 0 i x), norm_nonneg ((smoothSlice hr 0).val.val i x)]
  have hb : ‖(smoothSlice hr 0).val.val i x‖ ≤ B :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₁
  rw [show (2 + 2 * C) * M.cutoffCost H i x = B + (2 * (C * B) + B) by unfold B; ring]
  exact (M.gauge 0 H).regular_bound hC hc 0 j i hx (ContinuousLinearMap.id ℝ V) hb h₂ h₃

end SmoothCurves.Metrics

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
