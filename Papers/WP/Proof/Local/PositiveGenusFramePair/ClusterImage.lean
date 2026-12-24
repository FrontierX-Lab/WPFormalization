import Papers.WP.Proof.Local.PositiveGenusFramePair.Tuple
import Papers.WP.Proof.Local.PositiveGenusScreen.SameComponent
import Papers.WP.Proof.Local.NativeRootBudget.AtPoint
import Papers.WP.Proof.Local.FilledComponent.BasedCarrier
import Papers.WP.Proof.Geometry.ActualCorePI1.Coordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FramePair
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.BasedCarrier
open WP.V5.Stage1 WP.V5.Stage1.FinitePrimitive WP.V5.PreassignedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance clusterLiftDiscrete : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance clusterLiftFree : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l

/-- The constructed joint cluster's SAME full physical interior is the true
source image of its own actual complete finite boundary cut. -/
theorem constructed_cluster_image_is_actual_cut
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) :
    let F0:=clusterCurves B hc h W D s.val
    let hn:=clusterCurves_nonempty B hc h W D s.val
    let N:=catalogueNetwork B hc l F0
    letI : PreconnectedSpace N.support:=catalogueNetwork_preconnected B hc l F0
      (clusterCurves_preconnected B hc h W D s.val)
    let z:=catalogueBasepoint B F0 hn
    let hz:=catalogueBasepoint_mem B F0 hn
    filledInterior B hc h W D (originalSupportingPieces B hc l) s=
      sourceImage B hc l (CorePI1.actualBoundaryCut B hc l F0 z hz N
        (catalogueNetwork_support B hc l F0) s.property) z := by
  dsimp only
  let F0:=clusterCurves B hc h W D s.val
  let hn:=clusterCurves_nonempty B hc h W D s.val
  let N:=catalogueNetwork B hc l F0
  let : PreconnectedSpace N.support:=catalogueNetwork_preconnected B hc l F0
    (clusterCurves_preconnected B hc h W D s.val)
  let z:=catalogueBasepoint B F0 hn
  let hz:=catalogueBasepoint_mem B F0 hn
  change (CoreAmbientCut.actualCorePiece B hc l F0 z hz N (catalogueNetwork_support B hc l F0) s.property).point ''
      intrinsicInterior (CoreAmbientCut.actualCorePiece B hc l F0 z hz N (catalogueNetwork_support B hc l F0) s.property).model=_
  rw [CorePI1.actualCorePiece_as_sourceCut,IntrinsicULift.sourcePiece_image]
  let hNon : 2≤F0.card ∨ ∃gamma∈F0,¬SimpleTrace B gamma:=s.property
  let F:=CorePI1.actualBoundaryCut B hc l F0 z hz N (catalogueNetwork_support B hc l F0) hNon
  let hF:=CorePI1.actualBoundaryCut_simple B hc l F0 z hz N (catalogueNetwork_support B hc l F0) hNon
  let hdF:=CorePI1.actualBoundaryCut_disjoint B hc l F0 z hz N (catalogueNetwork_support B hc l F0) hNon
  let hzF:=CorePI1.actualBoundaryCut_point B hc l F0 z hz N (catalogueNetwork_support B hc l F0) hNon
  change CoherentLift.sourceIsometry B.surface hc l ''
    (closedPieceAmbientMap l.group F z '' intrinsicInterior
      (OriginalBD.borderedGeometry l.group F z hzF
        (CoherentLift.source_lift_finite_area B.surface hc l) hF hdF))=sourceImage B hc l F z
  rw [IntrinsicBoundary.ambient_image_interior]
  rfl

end WP.V5.Local.FramePair
