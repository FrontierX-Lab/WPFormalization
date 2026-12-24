import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Actual
import Papers.WP.Proof.Geometry.CarrierMonodromy.Original
import Papers.WP.Proof.Geometry.ActualSupportMinimality.Intrinsic

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

include hc l in
/-- The paper's literal CONNECTED-component fibre is identified with the
existing true path carrier of the SAME actual original network. Only the
previously registered ordinary CW local-connectivity input is reused. -/
theorem liftComponent_eq_pathCarrier (N : EmbeddedNetwork.{u,0} B.surface.Point)
    (hN : N.support = carrier B s) :
    liftedCarrierComponent B s (ConnectedComponents.mk ⟨z, hz⟩) =
      CarrierHull.liftedPathCarrier B s z := by
  rw [CarrierComponents.liftedCarrierComponent_eq_connectedComponentIn B s z hz]
  have hp := CarrierComponents.network_pathComponent_eq_connectedComponent B.surface hc l N z
    (show B.surface.project z ∈ N.support from hN.symm ▸ hz)
  rw [hN] at hp
  exact hp.symm

variable (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)

/-- Genuine original SupportingPieceData, constructed on the SAME actual
source and TRUE finite-network monodromy. The full intrinsic completion,
physical region/boundary companions, exact connected-component hull,
containment and minimality all have actual proof bodies. No support,
containment, minimality, budget or recording result is an input field. -/
def actualSupportingPieceData : SupportingPieceData B s where
  piece := actualCorePiece B hc l s z hz N hN hNon
  region := actualCorePiece_region B hc l s z hz N hN hNon
  boundary := actualCorePiece_boundaryData B hc l s z hz N hN hNon
  contains := actualCorePiece_contains B hc l s z hz N hN hNon
  liftComponent := ConnectedComponents.mk ⟨z, hz⟩
  image_eq_hull := by
    rw [actualCorePiece_image, liftComponent_eq_pathCarrier B hc l s z hz N hN,
      CarrierHull.liftedPathHull_eq_core B hc l s z hz]
  minimal Q R _D hcont := by
    rw [actualCorePiece_image]
    exact SupportMinimal.projected_core_image_minimal B hc l s z hz Q R hcont

include hc l z hz N hN hNon in
/-- The exact existing full record, rather than a weaker shadow interface,
is inhabited by the actual original source construction. -/
theorem exists_actualSupportingPieceData : Nonempty (SupportingPieceData B s) :=
  ⟨actualSupportingPieceData B hc l s z hz N hN hNon⟩

end WP.V5.Stage1.CoreAmbientCut
