import Papers.WP.Proof.Geometry.JointCarrierArea.GraphArea
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Support

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.JointCarrierArea
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma)

/-- OWN area bridge for the TRUE core-support creator. The piece, intrinsic
area and ambient region are exactly those of actualSupportingPieceData.
No upper-area inequality or desired cut-region estimate is a premise. -/
theorem actual_support_area_eq_graph_complement :
    (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.model.surface.area univ =
      B.surface.area (((CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.point ''
        intrinsicInterior (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.model) \
          carrier B s) :=
  intrinsic_area_eq_graph_complement B hc l s _
    (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).region

/-- The actual region entering the eventual area sum is a genuine open
subset of the SAME source carrier, not an abstract finite-area model. -/
theorem actual_support_graph_complement_open :
    IsOpen (((CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.point ''
      intrinsicInterior (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.model) \
        carrier B s) :=
  isOpen_intrinsic_graph_complement B s _

/-- The graph really lies in this creator's interior, so graph deletion
cannot remove another component or change to a different containing piece. -/
theorem actual_support_carrier_subset :
    carrier B s ⊆ (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.point ''
      intrinsicInterior (CoreAmbientCut.actualSupportingPieceData B hc l s z hz N hN hNon).piece.model :=
  support_carrier_subset B s _

end WP.V5.Stage1.JointCarrierArea
