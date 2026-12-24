import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Component
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Region
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology Γ := CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul Γ ℍ := CarrierNative.inheritedLift_free B hc l s z hz

/-- A genuine native intrinsic piece in the original COMPLETE ambient
SL quotient, obtained from the actual ambient physical-boundary cut. -/
def slCorePiece (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    IntrinsicPiece (CompleteFiniteType.completeBorderedGeometry l.group
      (CoherentLift.source_lift_finite_area B.surface hc l)) :=
  FiniteCut.IntrinsicBoundary.intrinsicPiece l.group
    (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o
    (interior_subset_cutOpen B hc l s z hz o ho hgeo hB ho)
    (CoherentLift.source_lift_finite_area B.surface hc l)
    (ambientBoundaryCut_simple B hc l s z hz o ho hgeo hB)
    (ambientBoundaryCut_disjoint B hc l s z hz o ho hgeo hB)

/-- The FULL original-universe IntrinsicPiece is actually constructed:
normal metric/area, all primitive classes, full periods, phase/reversal,
physical slots, complete double, and interior-lift property come from
the actual finite-cut producer and the proved SAME-source ULift adapter. -/
def sourceCorePiece (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : IntrinsicPiece B :=
  IntrinsicULift.sourcePiece B hc l (slCorePiece B hc l s z hz o ho hgeo hB)

theorem slCorePiece_image (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    (slCorePiece B hc l s z hz o ho hgeo hB).point ''
      intrinsicInterior (slCorePiece B hc l s z hz o ho hgeo hB).model =
        OrbitSurface.projection l.group '' interior C := by
  unfold slCorePiece
  change FiniteCut.closedPieceAmbientMap l.group
    (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o ''
      intrinsicInterior (FiniteCut.OriginalBD.borderedGeometry l.group
        (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o
        (interior_subset_cutOpen B hc l s z hz o ho hgeo hB ho)
        (CoherentLift.source_lift_finite_area B.surface hc l)
        (ambientBoundaryCut_simple B hc l s z hz o ho hgeo hB)
        (ambientBoundaryCut_disjoint B hc l s z hz o ho hgeo hB)) = _
  rw [FiniteCut.IntrinsicBoundary.ambient_image_interior]
  change OrbitSurface.projection l.group '' FiniteCut.cutComponent l.group
    (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o = _
  rw [cutComponent_eq_interior B hc l s z hz o ho hgeo hB]

/-- The original point-map image is precisely the actual original core
interior image, retaining the literal original source projection. -/
theorem sourceCorePiece_image (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    (sourceCorePiece B hc l s z hz o ho hgeo hB).point ''
      intrinsicInterior (sourceCorePiece B hc l s z hz o ho hgeo hB).model =
        B.surface.project '' interior C := by
  unfold sourceCorePiece
  rw [IntrinsicULift.sourcePiece_image, slCorePiece_image, Set.image_image]
  rfl

/-- Actual physical frontier AND physical area semantics accompany this
SAME original intrinsic piece. They are constructed, not new fields. -/
theorem sourceCorePiece_region (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    IntrinsicRegionData B (sourceCorePiece B hc l s z hz o ho hgeo hB) :=
  IntrinsicULift.sourcePiece_region B hc l (slCorePiece B hc l s z hz o ho hgeo hB)
    (FiniteCut.RegionCompletion.intrinsicRegionData l.group
      (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o
      (interior_subset_cutOpen B hc l s z hz o ho hgeo hB ho)
      (ambientBoundaryCut_simple B hc l s z hz o ho hgeo hB)
      (ambientBoundaryCut_disjoint B hc l s z hz o ho hgeo hB)
      (CoherentLift.source_lift_finite_area B.surface hc l))

/-- Only DISTINCT AMBIENT boundary classes are required disjoint; the
full formal-slot catalogue and its possible repetitions are preserved. -/
theorem sourceCorePiece_boundaryData (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    IntrinsicBoundaryData B (sourceCorePiece B hc l s z hz o ho hgeo hB) :=
  IntrinsicULift.sourcePiece_boundaryData B hc l (slCorePiece B hc l s z hz o ho hgeo hB)
    (FiniteCut.IntrinsicBoundary.intrinsicBoundaryData l.group
      (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o
      (interior_subset_cutOpen B hc l s z hz o ho hgeo hB ho)
      (CoherentLift.source_lift_finite_area B.surface hc l)
      (ambientBoundaryCut_simple B hc l s z hz o ho hgeo hB)
      (ambientBoundaryCut_disjoint B hc l s z hz o ho hgeo hB))

theorem sourceCorePiece_domain (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    (sourceCorePiece B hc l s z hz o ho hgeo hB).model.surface.domain = C :=
  pieceDomain_eq B hc l s z hz o ho hgeo hB

theorem sourceCorePiece_group (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    (sourceCorePiece B hc l s z hz o ho hgeo hB).model.surface.Γ = DeckGroup Γ := by
  change DeckGroup (FiniteCut.pieceGroup l.group
    (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o) = _
  rw [pieceGroup_eq B hc l s z hz o ho hgeo hB]

end WP.V5.Stage1.CoreAmbientCut
