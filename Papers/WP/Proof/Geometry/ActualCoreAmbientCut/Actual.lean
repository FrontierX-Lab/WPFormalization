import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Piece
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual
import Papers.WP.Proof.Geometry.ActualCarrierInterior.Actual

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
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology (CarrierHull.carrierPSLGroup B hc l s z hz) :=
  FGCore.actualPSL_discrete B hc l s z hz
local instance : IsCancelSMul (CarrierHull.carrierPSLGroup B hc l s z hz) ℍ :=
  FGCore.actualPSL_free B hc l s z hz

/-- The original IntrinsicPiece of the TRUE nonannular finite carrier is
actually constructed on the original ambient universes. Its only ordinary
core geometry is the approved normal FG result; all actual cut, stabilizer,
primitive, boundary, double and source-transport data are constructed. -/
def actualCorePiece : IntrinsicPiece B :=
  sourceCorePiece B hc l s z hz z
    (CarrierInterior.actual_carrier_subset_core_interior B hc l s z hz N hN hNon
      (mem_pathComponentIn_self hz))
    (FGCore.Classical.finitelyGenerated_core_geometry
      (CarrierHull.carrierPSLGroup B hc l s z hz) (CarrierNative.inheritedLift B hc l s z hz)
      (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
      (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)).2.1
    (CompactCoreBoundary.core_boundary_compact
      (CarrierHull.carrierPSLGroup B hc l s z hz) (CarrierNative.inheritedLift B hc l s z hz)
      (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
      (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon))

theorem actualCorePiece_region : IntrinsicRegionData B (actualCorePiece B hc l s z hz N hN hNon) :=
  sourceCorePiece_region B hc l s z hz z _ _ _

theorem actualCorePiece_boundaryData :
    IntrinsicBoundaryData B (actualCorePiece B hc l s z hz N hN hNon) :=
  sourceCorePiece_boundaryData B hc l s z hz z _ _ _

theorem actualCorePiece_image :
    (actualCorePiece B hc l s z hz N hN hNon).point ''
      intrinsicInterior (actualCorePiece B hc l s z hz N hN hNon).model =
        B.surface.project '' interior C :=
  sourceCorePiece_image B hc l s z hz z _ _ _

theorem actualCorePiece_domain :
    (actualCorePiece B hc l s z hz N hN hNon).model.surface.domain = C :=
  sourceCorePiece_domain B hc l s z hz z _ _ _

theorem actualCorePiece_group :
    (actualCorePiece B hc l s z hz N hN hNon).model.surface.Γ = DeckGroup Γ :=
  sourceCorePiece_group B hc l s z hz z _ _ _

/-- EVERY point of EVERY original carried trace lies in the actually
constructed SAME original intrinsic piece, by the existing own true-core
interior containment proof. -/
theorem actualCorePiece_contains (γ : B.curves.Primitive) (hγ : γ ∈ s) :
    B.curves.trace γ ⊆ (actualCorePiece B hc l s z hz N hN hNon).point ''
      intrinsicInterior (actualCorePiece B hc l s z hz N hN hNon).model := by
  rw [actualCorePiece_image]
  exact CarrierInterior.original_traces_subset_projected_core_interior B hc l s z hz N hN hNon γ hγ

end WP.V5.Stage1.CoreAmbientCut
