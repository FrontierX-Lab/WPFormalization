import Papers.WP.Proof.Geometry.ActualRNRegion.InteriorOpen

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local instance spaceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance spaceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Remove only the proved universe lift from the SAME actual completed
core. No arbitrary high-universe data is lowered or replaced. -/
def actualCoreSpaceHomeomorph : (Q).model.surface.Point ≃ₜ Space K C :=
  (IntrinsicULift.pointEquiv (Space K C)).toHomeomorph

theorem actualCoreSpaceHomeomorph_val (p : (Q).model.surface.Point) :
    (actualCoreSpaceHomeomorph B hc l s z hz N hN hNon p).val =
      CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon p := rfl

/-- The exact actual interior dictionary for the generic convex quotient. -/
theorem actualCoreSpaceHomeomorph_preimage_interior :
    (actualCoreSpaceHomeomorph B hc l s z hz N hN hNon) ⁻¹'
      ((Subtype.val : Space K C → OrbitSurface K) ⁻¹' interior (imageDomain K C)) =
        intrinsicInterior (Q).model :=
  actualFullOrbitMap_preimage_interior B hc l s z hz N hN hNon

end WP.V5.Stage1.RNRegion
