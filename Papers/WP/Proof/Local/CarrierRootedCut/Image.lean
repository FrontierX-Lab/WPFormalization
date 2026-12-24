import Papers.WP.Proof.Local.CarrierRootedCut.Root
import Papers.WP.Proof.Local.SupportCreator.Images
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Support

/-! Normalize the ORIGINAL CarrierImage using the actual finite-primitive
support functor. Choice selects only the original catalogue/cluster parameters;
the chosen piece itself is then computed by that genuine factory. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CarrierRootedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.SupportCreator
open WP.V5.Stage1.FinitePrimitive WP.Critical.ShortConfiguration
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
  (SP:SupportingPieceClassics B hc)

abbrev Presentation := ΣF:Finset B.curves.Primitive,
  {c:CurveCluster B (finiteCatalogCurve B F) //
    2≤(clusterPrimitives B (finiteCatalogCurve B F) c).card ∨
      ∃gamma∈clusterPrimitives B (finiteCatalogCurve B F) c,¬SimpleTrace B gamma}

/-- Existing actual support factory, on these genuine finite parameters. -/
def presentationData (p:Presentation B) :
    SupportingPieceData B (clusterPrimitives B (finiteCatalogCurve B p.1) p.2.val) :=
  (originalSupportingPieces B hc l).support _ (clusterPrimitives_nonempty B _ p.2.val)
    (clusterPrimitives_preconnected B _ p.2.val) p.2.property

/-- Actual normalized presentations exist for every ORIGINAL source carrier.
This is proved by creator-independence, without new carrier/source fields. -/
theorem exists_presentation (Y:CarrierImage B hc SP) :
    ∃p:Presentation B,(presentationData B hc l p).piece.point ''
      intrinsicInterior (presentationData B hc l p).piece.model=Y.val := by
  have hy:Y.val∈allFilledImages B hc (originalSupportingPieces B hc l):=by
    rw [←allFilledImages_creator_eq B hc SP (originalSupportingPieces B hc l)]
    exact Y.property
  obtain ⟨F,c,hn,hY⟩:=hy
  exact ⟨⟨F,c,hn⟩,hY.symm⟩

def carrierPresentation (Y:CarrierImage B hc SP) : Presentation B:=
  Classical.choose (exists_presentation B hc l SP Y)

def normalizedPiece (Y:CarrierImage B hc SP) : IntrinsicPiece B:=
  (presentationData B hc l (carrierPresentation B hc l SP Y)).piece

theorem normalizedRegion (Y:CarrierImage B hc SP) : IntrinsicRegionData B (normalizedPiece B hc l SP Y) :=
  (presentationData B hc l (carrierPresentation B hc l SP Y)).region

theorem normalizedBoundary (Y:CarrierImage B hc SP) : IntrinsicBoundaryData B (normalizedPiece B hc l SP Y) :=
  (presentationData B hc l (carrierPresentation B hc l SP Y)).boundary

theorem normalized_image (Y:CarrierImage B hc SP) :
    (normalizedPiece B hc l SP Y).point '' intrinsicInterior (normalizedPiece B hc l SP Y).model=Y.val :=
  Classical.choose_spec (exists_presentation B hc l SP Y)

theorem normalized_nonempty (Y:CarrierImage B hc SP) :
    ((normalizedPiece B hc l SP Y).point '' intrinsicInterior (normalizedPiece B hc l SP Y).model).Nonempty := by
  let p:=carrierPresentation B hc l SP Y
  obtain ⟨gamma,hg⟩:=clusterPrimitives_nonempty B (finiteCatalogCurve B p.1) p.2.val
  obtain ⟨q,hq⟩:=primitive_trace_nonempty B gamma
  exact ⟨q,(presentationData B hc l p).contains gamma hg hq⟩

/-- Every other genuine realization of the SAME Y has this exact catalogue;
there is no dependence on the selected normalization/presentation. -/
theorem normalized_catalogue (Y:CarrierImage B hc SP) (Q:IntrinsicPiece B)
    (QD:IntrinsicRegionData B Q) (QB:IntrinsicBoundaryData B Q)
    (hY:Q.point '' intrinsicInterior Q.model=Y.val) :
    WP.V5.CarrierCut.boundaryCatalogue B (normalizedPiece B hc l SP Y)=
      WP.V5.CarrierCut.boundaryCatalogue B Q :=
  boundaryCatalogue_image_eq B hc l _ Q (normalizedRegion B hc l SP Y) QD
    (normalizedBoundary B hc l SP Y) QB ((normalized_image B hc l SP Y).trans hY.symm)
end WP.V5.CarrierRootedCut
