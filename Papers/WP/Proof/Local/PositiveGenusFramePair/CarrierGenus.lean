import Papers.WP.Proof.Local.PositiveGenusFramePair.ClusterImage
import Papers.WP.Proof.Topology.ActualFiniteCutGlobalComponentFactory

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.FramePair
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.BasedCarrier
open WP.V5.Stage1 WP.V5.Stage1.FinitePrimitive WP.V5.PreassignedCut WP.V5.Local.PositiveGenusScreen
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance carrierLiftDiscrete : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance carrierLiftFree : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l

/-- Actual same-support positive genus, from original once-crossing axes
carried by ONE true lifted support. The source creator is the genuine existing
factory; its native cut, source image, matrix containment and genus are proved. -/
theorem constructed_cluster_positive_genus_of_carried_pair
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (z : ℍ)
    (hz : z∈liftedInterior B hc h W D (originalSupportingPieces B hc l) s)
    (u : Fin 2→PrimitiveAxis (DeckGroup l.group) univ)
    (hu : ∀i,(l.equivalence ((deckEquiv l.group).symm (u i).deck):PSL2)∈
      (liftedSupportStabilizer B hc h W D (originalSupportingPieces B hc l) s z).map
        (sourceGroup B.surface h).val.group.subtype)
    (hsu : ∀i,(FreeLoops.primitiveLoop l.group (u i)).Simple)
    (hCross : SingleCrossing (FreeLoops.primitiveLoop l.group (u 0)) (FreeLoops.primitiveLoop l.group (u 1))) :
    0<(clusterSupport B hc h W D (originalSupportingPieces B hc l) s.val s.property).piece.model.genus := by
  let F0:=clusterCurves B hc h W D s.val
  let hn:=clusterCurves_nonempty B hc h W D s.val
  let N:=catalogueNetwork B hc l F0
  let : PreconnectedSpace N.support:=catalogueNetwork_preconnected B hc l F0
    (clusterCurves_preconnected B hc h W D s.val)
  let w:=catalogueBasepoint B F0 hn
  let hw:=catalogueBasepoint_mem B F0 hn
  let hNon : 2≤F0.card ∨ ∃gamma∈F0,¬SimpleTrace B gamma:=s.property
  let F:=CorePI1.actualBoundaryCut B hc l F0 w hw N (catalogueNetwork_support B hc l F0) hNon
  let hF:=CorePI1.actualBoundaryCut_simple B hc l F0 w hw N (catalogueNetwork_support B hc l F0) hNon
  let hdF:=CorePI1.actualBoundaryCut_disjoint B hc l F0 w hw N (catalogueNetwork_support B hc l F0) hNon
  let hwCut:=CorePI1.actualBoundaryCut_point B hc l F0 w hw N (catalogueNetwork_support B hc l F0) hNon
  let Y:=filledInterior B hc h W D (originalSupportingPieces B hc l) s
  have hY : Y=sourceImage B hc l F w:=constructed_cluster_image_is_actual_cut B hc h l W D s
  have hzY : B.surface.project z∈Y:=hz
  have hzCut : z∈cutOpen l.group F:=actual_source_image_preimage_subset_cutOpen B hc l F w (hY ▸ hzY)
  have huCut (i : Fin 2) : (((deckEquiv l.group).symm (u i).deck:l.group):SL(2,ℝ))∈pieceGroup l.group F z :=
    original_support_generator_mem_actual_cut B hc h l F w Y hY.subset z hzY _ (hu i)
  have hzW : OrbitSurface.projection l.group z∈ambientComponentImage l.group F w:=by
    have hzSource : B.surface.project z∈sourceImage B hc l F w:=hY ▸ hzY
    obtain ⟨q,hq,hqz⟩:=hzSource
    have he : q=OrbitSurface.projection l.group z:=
      (CoherentLift.sourceIsometry B.surface hc l).injective
        (hqz.trans (CoherentLift.sourceIsometry_projection B.surface hc l z).symm)
    rwa [←he]
  have hImages : ambientComponentImage l.group F z=ambientComponentImage l.group F w:=
    WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory.ambient_images_eq_of_meet l.group F z w hzCut
      ⟨OrbitSurface.projection l.group z,⟨z,mem_cutComponent l.group F z hzCut,rfl⟩,hzW⟩
  have hg:=actual_same_image_cut_positive_genus l.group F F z w hzCut hwCut
    (CoherentLift.source_lift_finite_area B.surface hc l) hF hdF hF hdF hImages
    (u 0) (u 1) (huCut 0) (huCut 1) (hsu 0) (hsu 1) hCross
  change 0<(CoreAmbientCut.actualCorePiece B hc l F0 w hw N (catalogueNetwork_support B hc l F0) hNon).model.genus
  rw [CorePI1.actualCorePiece_as_sourceCut]
  exact hg

end WP.V5.Local.FramePair
