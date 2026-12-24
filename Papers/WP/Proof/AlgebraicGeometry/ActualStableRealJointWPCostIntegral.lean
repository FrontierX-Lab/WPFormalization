import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCutoffCost
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPEnergyTests

/-! The cutoff cost is integrable even on a compact chart meeting the nodal locus. -/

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
  {K : Set (RealModel (WP.dimension g n))}

theorem cost_integrable (hk : IsCompact K) (hi : K ⊆ (charts hr).C.chart i)
    (he : IntegrableOn (fun x => ‖fderiv ℝ (H.value i) x‖ ^ 2) K)
    (hf : IntegrableOn (fun x => ‖M.curvature 0 i x‖) K)
    (hg : IntegrableOn (fun x => ‖(M.connections.potential 0).form i x‖ ^ 2) K) :
    IntegrableOn (M.cutoffCost H i) K := by
  have hw : ContinuousOn ((smoothSlice hr 0).val.val i) K := fun x hx =>
    ((charts hr).C.smoothAt (smoothSlice hr 0).val i (hi hx)).continuousAt.continuousWithinAt
  have hv := ((reference hr 0).smooth i).continuousOn.mono hi
  exact (((hf.add (hw.norm.integrableOn_compact hk)).add he).add hg).add
    ((hv.norm.pow 2).integrableOn_compact hk)

theorem cost_from_local (hk : IsCompact K) (hi : K ⊆ (charts hr).C.chart i)
    (he : ∀ p ∈ K, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ IntegrableOn
      (fun x => ‖fderiv ℝ (H.value i) x‖ ^ 2) (U ∩ smoothOpen hr i))
    (hf : ∀ p ∈ K, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      IntegrableOn (fun x => ‖M.curvature 0 i x‖) (U ∩ smoothOpen hr i) ∧
      IntegrableOn (fun x => ‖(M.connections.potential 0).form i x‖ ^ 2)
        (U ∩ smoothOpen hr i)) :
    IntegrableOn (M.cutoffCost H i) K := by
  apply M.cost_integrable H i hk hi (Boundary.integrate_chart i hk hi he)
  · apply Boundary.integrate_chart i hk hi
    intro p hp
    obtain ⟨U, ho, hu, hw, _⟩ := hf p hp
    exact ⟨U, ho, hu, hw⟩
  apply Boundary.integrate_chart i hk hi
  intro p hp
  obtain ⟨U, ho, hu, _, hv⟩ := hf p hp
  exact ⟨U, ho, hu, hv⟩

end SmoothCurves.Metrics

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
