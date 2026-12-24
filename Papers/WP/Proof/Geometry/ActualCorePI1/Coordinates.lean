import Papers.WP.Proof.Geometry.ActualCorePI1.CarrierPoint
import Papers.WP.Proof.Geometry.ActualCorePI1.PieceGroupMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology Γ := CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul Γ ℍ := CarrierNative.inheritedLift_free B hc l s z hz

include N hN hNon in
theorem actualCorePoint_interior : z ∈ interior C :=
  CarrierInterior.actual_carrier_subset_core_interior B hc l s z hz N hN hNon (mem_pathComponentIn_self hz)

include N hN hNon in
theorem actualCoreBoundary_regular : LocallyGeodesicBoundary C := by
  let := FGCore.actualPSL_discrete B hc l s z hz
  let := FGCore.actualPSL_free B hc l s z hz
  exact (FGCore.Classical.finitelyGenerated_core_geometry
    (CarrierHull.carrierPSLGroup B hc l s z hz) (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)).2.1

include N hN hNon in
theorem actualCoreBoundary_compact : IsCompact (boundary Γ C) := by
  let := FGCore.actualPSL_discrete B hc l s z hz
  let := FGCore.actualPSL_free B hc l s z hz
  exact CompactCoreBoundary.core_boundary_compact
    (CarrierHull.carrierPSLGroup B hc l s z hz) (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)

/-- Named coordinates for the already constructed exact original cut,
using only PROVED actual normal core geometry. -/
def actualBoundaryCut : Finset (Classes.Primitive l.group) :=
  CoreAmbientCut.ambientBoundaryCut B hc l s z hz z (actualCorePoint_interior B hc l s z hz N hN hNon)
    (actualCoreBoundary_regular B hc l s z hz N hN hNon) (actualCoreBoundary_compact B hc l s z hz N hN hNon)

theorem actualBoundaryCut_simple (c : Classes.Primitive l.group)
    (hcF : c ∈ actualBoundaryCut B hc l s z hz N hN hNon) :
    Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)) :=
  CoreAmbientCut.ambientBoundaryCut_simple B hc l s z hz z _ _ _ c hcF

theorem actualBoundaryCut_disjoint (c : Classes.Primitive l.group)
    (hcF : c ∈ actualBoundaryCut B hc l s z hz N hN hNon)
    (d : Classes.Primitive l.group) (hdF : d ∈ actualBoundaryCut B hc l s z hz N hN hNon)
    (hne : c ≠ d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) :=
  CoreAmbientCut.ambientBoundaryCut_disjoint B hc l s z hz z _ _ _ c hcF d hdF hne

theorem actualBoundaryCut_point : z ∈ FiniteCut.cutOpen l.group (actualBoundaryCut B hc l s z hz N hN hNon) :=
  CoreAmbientCut.interior_subset_cutOpen B hc l s z hz z _ _ _ (actualCorePoint_interior B hc l s z hz N hN hNon)

theorem actualBoundaryCut_group :
    FiniteCut.pieceGroup l.group (actualBoundaryCut B hc l s z hz N hN hNon) z = Γ :=
  CoreAmbientCut.pieceGroup_eq B hc l s z hz z _ _ _

/-- Full existing IntrinsicPiece RECORD identity, not only its point type
or a scalar volume identity. The normal proof arguments are irrelevant. -/
theorem actualCorePiece_as_sourceCut : (Q) = IntrinsicULift.sourcePiece B hc l
    (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group (actualBoundaryCut B hc l s z hz N hN hNon) z
      (actualBoundaryCut_point B hc l s z hz N hN hNon)
      (CoherentLift.source_lift_finite_area B.surface hc l)
      (actualBoundaryCut_simple B hc l s z hz N hN hNon)
      (actualBoundaryCut_disjoint B hc l s z hz N hN hNon)) := rfl

end WP.V5.Stage1.CorePI1
