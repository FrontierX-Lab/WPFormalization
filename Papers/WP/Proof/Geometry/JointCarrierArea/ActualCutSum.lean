import Papers.WP.Proof.Geometry.JointCarrierArea.ActualPieceArea
import Papers.WP.Proof.Geometry.JointCarrierArea.AreaPartition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.JointCarrierArea
open Set MeasureTheory _root_.Topology WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel

/-- These ordinary topologies are DERIVED on the original source carrier
from its already proved SAME-quotient isometry. No source field is added. -/
theorem source_countable_locally_connected (S : QuotientSurface.{u})
    (hc : S.domain = univ) (l : SL2Lift (sourceDeck S)) :
    SecondCountableTopology S.Point ∧ LocallyConnectedSpace S.Point := by
  let _ : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
  let _ : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
  let _ : LocallyConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.isCoinducing.locallyConnectedSpace
  let e := CoherentLift.sourceIsometry S hc l
  exact ⟨e.toHomeomorph.symm.isEmbedding.secondCountableTopology,
    e.toHomeomorph.isQuotientMap.isCoinducing.locallyConnectedSpace⟩

/-- Exact area decomposition after cutting the SAME support along its whole
actual finite graph. No disk/cusp/collar classification or area estimate is
assumed. The regions are literal connected components of the open complement. -/
theorem support_area_eq_tsum_graph_regions (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s : Finset B.curves.Primitive) (S : SupportingPieceData B s) :
    S.piece.model.surface.area univ =
      ∑' c : ConnectedComponents {p : B.surface.Point // p ∈ ((S.piece.point '' intrinsicInterior S.piece.model) \ carrier B s)},
        B.surface.area (openComponentRegion
          ((S.piece.point '' intrinsicInterior S.piece.model) \ carrier B s) c) := by
  obtain ⟨hsecond,hlocal⟩ := source_countable_locally_connected B.surface hc l
  let _ := hsecond
  let _ := hlocal
  rw [intrinsic_area_eq_graph_complement B hc l s _ S.region]
  exact open_area_eq_tsum_components _ _ (isOpen_intrinsic_graph_complement B s S.piece)

end WP.V5.Stage1.JointCarrierArea
