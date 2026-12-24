import Papers.WP.Proof.Local.HullComponents.Support
import Papers.WP.Proof.Local.SupportCosets.Reference
import Papers.WP.Proof.Local.WordClusters.CatalogClusters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.V5.Local.HullComponents WP.V5.Local.GraphOrbits
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

/-- The literal fixed reference component projects onto its WHOLE actual
support. This derivation uses genuine graph-component hull coverage and the
approved plane theorem; it does not use the old cut-cover orbit dictionary. -/
theorem reference_projection_surjective (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) :
    B.surface.project '' referenceLift B hc h W D SP s=filledInterior B hc h W D SP s := by
  let F := clusterCurves B hc h W D s.val
  let P := clusterSupport B hc h W D SP s.val s.property
  let x := referencePoint B hc h W D SP s
  have hConn : IsPreconnected (carrier B F) := clusterCurves_preconnected B hc h W D s.val
  have hxY : B.surface.project x ∈ P.piece.point '' intrinsicInterior P.piece.model :=
    referencePoint_mem B hc h W D SP s
  have hxHull : x ∈ B.surface.project ⁻¹' (B.surface.project ''
      interior (closedGeodesicHull (liftedCarrierComponent B F P.liftComponent))) := by
    change B.surface.project x ∈ B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B F P.liftComponent))
    rw [←P.image_eq_hull]
    exact hxY
  obtain ⟨d,hxd⟩ := mem_iUnion.mp
    ((projected_hull_preimage_eq_union B hc F hConn P.liftComponent).subset hxHull)
  have he := support_lift_eq_hull_interior B hc l F hConn P d x hxd
  change referenceLift B hc h W D SP s=interior (closedGeodesicHull (liftedCarrierComponent B F d)) at he
  rw [he]
  exact component_hull_eq_support B hc F hConn P d

end WP.V5.Local.PhysicalReindex
