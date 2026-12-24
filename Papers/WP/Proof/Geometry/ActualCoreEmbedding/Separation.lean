import Papers.WP.Proof.Geometry.ActualCoreEmbedding.Families
import Papers.WP.Proof.Local.ClusterHulls.PlaneOnly

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreEmbedding
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- Distinct actual upstairs carrier components have disjoint hull
interiors. Actual finite intersection chains are PROVED, and only the
independently reviewed ordinary PLANE hull geometry is deferred. -/
theorem deck_hull_interiors_disjoint (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
    (hz : B.surface.project z ∈ carrier B s) (a : l.group)
    (ha : a ∉ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz) :
    Disjoint (interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)))
      (interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s (a • z)))) := by
  have hza : B.surface.project (a • z) ∈ carrier B s := by
    rw [CarrierMonodromy.source_project_smul B.surface hc l]
    exact hz
  let A := CarrierChains.originalLineFamily B hc l s z
  let D := CarrierChains.originalLineFamily B hc l s (a • z)
  have hLA : ∀ L ∈ A, ClusterHulls.IsLine L := CarrierChains.originalLineFamily_are_lines B hc l s z
  have hLD : ∀ L ∈ D, ClusterHulls.IsLine L := CarrierChains.originalLineFamily_are_lines B hc l s (a • z)
  have hA : ClusterHulls.IntersectionConnected A := CarrierChains.originalLineFamily_intersection_connected B hc l s z hz
  have hD : ClusterHulls.IntersectionConnected D := CarrierChains.originalLineFamily_intersection_connected B hc l s (a • z) hza
  have hd : Disjoint (ClusterHulls.lineUnion A) (ClusterHulls.lineUnion D) := by
    change Disjoint (⋃ L ∈ A, L) (⋃ L ∈ D, L)
    rw [CarrierChains.originalLineFamily_union, CarrierChains.originalLineFamily_union]
    rw [Set.disjoint_left]
    intro x hx hy
    apply ha
    apply CarrierMonodromy.mem_carrierDeckGroup_of_joinedIn B.surface hc l (carrier B s) z hz a
    exact hx.trans hy.symm
  have hg := (WP.V5.Local.ClusterHulls.Classical.line_hull_geometry A hLA hA).1 D hLD hD hd
  change Disjoint (interior (closedGeodesicHull (⋃ L ∈ A, L)))
    (interior (closedGeodesicHull (⋃ L ∈ D, L))) at hg
  simpa only [A, D, CarrierChains.originalLineFamily_union] using hg

end WP.V5.Stage1.CoreEmbedding
