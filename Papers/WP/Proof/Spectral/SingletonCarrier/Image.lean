import Papers.WP.Proof.Spectral.SingletonCarrier.Words
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support

/-! Actual physical support identification by the two EXISTING minimal
support records. No image equality, topology, count or filling is a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.SingletonCarrier
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.PrimitiveNetwork

/-- Two genuine minimal supporting completions of the SAME original finite
curve family have the SAME actual physical open image. Both complete normal
region and boundary companions enter the old minimality clauses. -/
theorem supportingPiece_image_eq {B:BorderedGeometry.{u,v}} {F:Finset B.curves.Primitive}
    (P Q:SupportingPieceData B F) :
    P.piece.point '' intrinsicInterior P.piece.model=Q.piece.point '' intrinsicInterior Q.piece.model :=
  Subset.antisymm (P.minimal Q.piece Q.region Q.boundary Q.contains)
    (Q.minimal P.piece P.region P.boundary P.contains)

/-- Exact comparison for a singleton actual cluster against the constructed
primitive network support. Trace containment or matching tags is not used as
an equality shortcut. -/
theorem singleton_cluster_image_eq_actual
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (W:Finset PSL2) (D:WordRootFamily (sourceGroup B.surface h) W)
    (SP:SupportingPieceClassics B hc) (s:SupportCluster B hc h W D)
    (l:SL2Lift (sourceDeck B.surface)) (gamma:B.curves.Primitive) (hns:¬SimpleTrace B gamma)
    (hSingle:clusterCurves B hc h W D s.val={gamma}) :
    filledInterior B hc h W D SP s=
      (actualNonsimpleSupport B hc l gamma hns).piece.point ''
        intrinsicInterior (actualNonsimpleSupport B hc l gamma hns).piece.model := by
  let P:=clusterSupport B hc h W D SP s.val s.property
  let Q:=actualNonsimpleSupport B hc l gamma hns
  apply Subset.antisymm
  · apply P.minimal Q.piece Q.region Q.boundary
    intro delta hd
    have he:delta=gamma:=by rwa [hSingle,Finset.mem_singleton] at hd
    subst delta
    exact Q.contains gamma (Finset.mem_singleton_self gamma)
  · apply Q.minimal P.piece P.region P.boundary
    intro delta hd
    have he:delta=gamma:=Finset.mem_singleton.mp hd
    subst delta
    apply P.contains gamma
    rw [hSingle]
    exact Finset.mem_singleton_self gamma

/-- The actual one-word/root1/nonannular cluster PRODUCES the exact physical
support equality for every original nonsimple primitive, before all tests. -/
theorem single_word_filledInterior_eq_actual
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (SP:SupportingPieceClassics B hc) (l:SL2Lift (sourceDeck B.surface))
    (gamma:B.curves.Primitive) (hns:¬SimpleTrace B gamma) :
    filledInterior B hc h (singleWord B h gamma) (singleRoots B h gamma) SP
      (singleSupportCluster B h gamma hc hns)=
      (actualNonsimpleSupport B hc l gamma hns).piece.point ''
        intrinsicInterior (actualNonsimpleSupport B hc l gamma hns).piece.model :=
  singleton_cluster_image_eq_actual B hc h _ _ SP _ l gamma hns
    (singleSupportCluster_curves B h gamma hc hns)

end WP.V5.Stage1.SingletonCarrier
