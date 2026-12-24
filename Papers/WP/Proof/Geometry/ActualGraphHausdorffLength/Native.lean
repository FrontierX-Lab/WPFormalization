import Papers.WP.Proof.Geometry.ActualGraphHausdorffLength.Network
import Papers.WP.Proof.Geometry.JointCarrierArea.NativeGraphArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.GraphHausdorffLength
open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open StrongTrace JointCarrierArea

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon

/-- The SAME native graph's actual intrinsic H1 measure is bounded by
original physical primitive periods. The primitive dictionary and each
length identity are actually proved, not supplied as a new budget field.
This is a graph bound only: a two-sided boundary can count it twice. -/
theorem actual_native_graph_hausdorff_one_le_original_periods :
    (Measure.hausdorffMeasure 1 : Measure (Q).model.surface.Point)
      (nativeGraph B hc l s z hz N hN hNon) ≤
      ENNReal.ofReal (∑ γ ∈ s, B.curves.length γ) := by
  obtain ⟨beta,hbeta,hGraph⟩ := nativeGraph_eq_finite_trace_union B hc l s z hz N hN hNon
  rw [hGraph]
  have hb := finite_primitive_carrier_hausdorff_one_le_total_period (Q).model beta
  have he (γ : s) : (Q).model.curves.length (beta γ) = B.curves.length γ.val := by
    rw [←(Q).length_preserved (beta γ),(hbeta γ).1]
  have hsum : (∑ γ : s, (Q).model.curves.length (beta γ)) = ∑ γ ∈ s, B.curves.length γ := by
    simp_rw [he]
    exact Finset.sum_coe_sort s (fun γ => B.curves.length γ)
  rwa [hsum] at hb

end WP.V5.Stage1.GraphHausdorffLength
