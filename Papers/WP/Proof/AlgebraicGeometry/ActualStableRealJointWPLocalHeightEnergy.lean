import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFrameDomination

/-! Square integrability of the derivative of an invariant exhaustion near a test point. -/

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

open Poincare ComplexEtale.Crossing

theorem local_height_energy (T : Test hr) (h : Test.Positive hr T)
    (i : Idx) (p : V) (hp : p ∈ (charts hr).C.chart i)
    (hT : Dominates (smoothOpen hr i) p (T.value i)) :
    ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      IntegrableOn (fun x => ‖fderiv ℝ ((Test.height hr T h).value i) x‖ ^ 2)
        (U ∩ smoothOpen hr i) := by
  obtain ⟨C,B,_,hb⟩ := dominated_height hr T h i p hp hT
  let N := ‖fderiv ℝ C.coord p‖ + 1
  have hv : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ C.coord x‖ < N :=
    (C.smooth.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (by unfold N; linarith))
  obtain ⟨W, A, D, hW, hp', ha, _, hd⟩ := Smoothing.controlled_chart
    (C.smooth.of_le (show (1 : ℕ∞ω) ≤ ω by simp)) C.derivative
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp
    ((hW.eventually_mem hp').and (C.maps.and (hb.and hv)))
  let P : Poincare.Patch (U ∩ smoothOpen hr i) := {
    punctured := mask C.axes
    coord := C.coord
    chart := fun _ hx => (hU hx.1).2.1 hx.2
    inj := ha.mono fun _ hx => (hU hx.1).1
    deriv := A
    differentiable := fun _ hx => (hd _ (hU hx.1).1).1 }
  have hs := ho.inter (smooth_open hr i)
  obtain ⟨L, hl⟩ := Poincare.Patch.frame_domination (S := U ∩ smoothOpen hr i) B N D
  have hI := Gauge.bounded_det (g := g) (n := n) hs P.injective P.bounded P.differentiableOn
  have hm := ((Test.height hr T h).smooth i).continuousOn_fderiv_of_isOpen
    (smooth_open hr i) (by simp)
  refine ⟨U, ho, hu, Integrable.mono' (hI.const_mul L)
    (((hm.norm.pow 2).mono inter_subset_right).aestronglyMeasurable hs.measurableSet) ?_⟩
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  obtain ⟨hx', _, hb', hn⟩ := hU hx.1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply hl P x hx _ _ _ (hd x hx').2
  · have he : C.frame x = P.frame x := by
      rw [Coordinates.frame, (hd x hx').1.fderiv, ContinuousLinearMap.inverse_equiv]
      rfl
    rw [← he]
    exact hb' hx.2
  rw [← (P.differentiable x hx).fderiv]
  exact hn.le

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
