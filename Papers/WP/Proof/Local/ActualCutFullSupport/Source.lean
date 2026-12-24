import Papers.WP.Proof.Local.ActualCutFullSupport.Carrier
import Papers.WP.Proof.Local.CarrierRootedCut.Injection
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Region

/-! Source-facing inverse preimage on actual contributing finite-cut roots.
The original carrier is produced from the full word-hull event, not defined
as the range of a record map. Arbitrary extra cut edges are not identified
with the carrier's complete boundary catalogue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutFullSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.SupportConjugation
open WP.V5.Local.TupleAnnular
open WP.V5.Local.BasedCarrier WP.V5.Local.FilledComponent WP.V5.Local.WordClusters
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance sourceFullLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance sourceFullLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>FiniteCut.finiteCutQuotientSurface l.group HF F hs hd z hz

def originalPiece : IntrinsicPiece B:=
  WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l
    (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz HF hs hd)

theorem originalPiece_image :
    (originalPiece B hc l F hs hd z hz).point ''
      intrinsicInterior (originalPiece B hc l F hs hd z hz).model=actualImage B l F z:=by
  rw [originalPiece,WP.V5.Stage1.IntrinsicULift.sourcePiece_image]
  change sourceIsometry B.surface hc l '' (FiniteCut.closedPieceAmbientMap l.group F z ''
    intrinsicInterior (FiniteCut.OriginalBD.borderedGeometry l.group F z hz HF hs hd))=_
  rw [FiniteCut.IntrinsicBoundary.ambient_image_interior]
  change sourceIsometry B.surface hc l '' (OrbitSurface.projection l.group '' FiniteCut.cutComponent l.group F z)=_
  rw [Set.image_image]
  have he:(fun x:ℍ=>sourceIsometry B.surface hc l (OrbitSurface.projection l.group x))=B.surface.project:=
    funext (sourceIsometry_projection B.surface hc l)
  rw [he]
  rfl

theorem originalPiece_region : IntrinsicRegionData B (originalPiece B hc l F hs hd z hz):=
  WP.V5.Stage1.IntrinsicULift.sourcePiece_region B hc l _
    (FiniteCut.RegionCompletion.intrinsicRegionData l.group F z hz hs hd HF)

theorem originalPiece_boundary : IntrinsicBoundaryData B (originalPiece B hc l F hs hd z hz):=
  WP.V5.Stage1.IntrinsicULift.sourcePiece_boundaryData B hc l _
    (FiniteCut.IntrinsicBoundary.intrinsicBoundaryData l.group F z hz HF hs hd)

variable (SP:SupportingPieceClassics B hc)
include h

theorem native_full_unique_original_carrier {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S))
    (hFull:WP.V5.Local.SupportConjugation.wordHullFillsDomain (S) a) :
    ∃!Y:CarrierImage B hc SP,Y.val=actualImage B l F z:=by
  obtain ⟨E,t,ht⟩:=full_selects_original_carrier B hc h l F hs hd z hz SP a ha hFull
  have hy:actualImage B l F z∈allFilledImages B hc SP:=by
    refine ⟨catalog B hc h (shortBasedWords a) E,?_⟩
    rw [filledImages_word_catalog]
    exact ⟨t,ht.symm⟩
  refine ⟨⟨actualImage B l F z,hy⟩,rfl,?_⟩
  intro Y hY
  exact Subtype.ext hY

/-- The inverse produced carrier has exactly the SAME full physical
boundary catalogue as the actual finite-cut component, including retained
paired formal sides in its separate boundary directory. -/
theorem native_full_carrier_catalogue {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S))
    (hFull:WP.V5.Local.SupportConjugation.wordHullFillsDomain (S) a) :
    ∃Y:CarrierImage B hc SP,Y.val=actualImage B l F z ∧
      WP.V5.CarrierCut.boundaryCatalogue B (WP.V5.CarrierRootedCut.normalizedPiece B hc l SP Y)=
        WP.V5.CarrierCut.boundaryCatalogue B (originalPiece B hc l F hs hd z hz):=by
  obtain ⟨Y,hY,_⟩:=native_full_unique_original_carrier B hc h l F hs hd z hz SP a ha hFull
  exact ⟨Y,hY,WP.V5.CarrierRootedCut.normalized_catalogue B hc l SP Y _
    (originalPiece_region B hc l F hs hd z hz) (originalPiece_boundary B hc l F hs hd z hz)
    ((originalPiece_image B hc l F hs hd z hz).trans hY.symm)⟩
end WP.V5.CutFullSupport
