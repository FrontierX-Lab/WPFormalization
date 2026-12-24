import Papers.WP.Proof.Local.GraphOrbits.Orbits
import Papers.WP.Proof.Local.GraphOrbits.Clusters
import Papers.WP.Proof.Local.NativeWordHull.ClopenComponents
import Papers.WP.Proof.Local.CoreCover.SourceContinuity
import Papers.WP.Proof.Critical.ShortConfigurationRecordingClusters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.GraphOrbits
open WP.V5.Local.ClusterHulls WP.V5.Local.BoundaryWords WP.V5.Local.NativeWordHull
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

/-- A WHOLE original upstairs component meeting an actual finite trace
cluster equals its component in that exact cluster graph. The true finite
cluster partition is clopen; no component assignment is a field. -/
theorem trace_cluster_component_eq (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    {r : ℕ} (gamma : Fin r → B.curves.Primitive)
    (c : WP.Critical.ShortConfiguration.CurveCluster B gamma) (p : UpperHalfPlane)
    (hp : p ∈ B.surface.project ⁻¹'
      carrier B (WP.Critical.ShortConfiguration.clusterPrimitives B gamma c)) :
    connectedComponentIn (B.surface.project ⁻¹' ⋃ i, B.curves.trace (gamma i)) p=
      connectedComponentIn (B.surface.project ⁻¹'
        carrier B (WP.Critical.ShortConfiguration.clusterPrimitives B gamma c)) p := by
  let W := WP.Critical.ShortConfiguration.traceFamily B gamma
  let G := ⋃ i, W i
  let U := WP.FiniteIntersectionClusters.carrier W c
  have hUSub : U ⊆ G := by
    change WP.FiniteIntersectionClusters.carrier W c ⊆ ⋃ i, W i
    rw [←WP.FiniteIntersectionClusters.iUnion_carrier W]
    exact subset_iUnion (fun d => WP.FiniteIntersectionClusters.carrier W d) c
  have hpU : p ∈ B.surface.project ⁻¹' U := by
    rwa [WP.Critical.ShortConfiguration.clusterPrimitives_carrier] at hp
  let f : B.surface.project ⁻¹' G → G := fun z => ⟨B.surface.project z.val,z.property⟩
  have hf : Continuous f := ((WP.V5.Local.CoreCover.source_projection_continuous B.surface hc).comp
    continuous_subtype_val).subtype_mk _
  have hC : IsClopen {z : B.surface.project ⁻¹' G | z.val ∈ B.surface.project ⁻¹' U} :=
    (finite_cluster_carrier_clopen W (fun i => primitiveTrace_isCompact B (gamma i)) c).preimage hf
  have hpG : p ∈ B.surface.project ⁻¹' G := hUSub hpU
  have hSub := graph_component_subset_clopen (B.surface.project ⁻¹' G) (B.surface.project ⁻¹' U)
    hC p hpG hpU
  have he : connectedComponentIn (B.surface.project ⁻¹' G) p=
      connectedComponentIn (B.surface.project ⁻¹' U) p := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hpG) hSub
    · exact connectedComponentIn_mono p (preimage_mono hUSub)
  rw [WP.Critical.ShortConfiguration.clusterPrimitives_carrier]
  exact he

/-- The actual selected supporting piece of a cluster agrees with the
projected hull of the WHOLE ambient graph component at any point in that
cluster. All common-lift and component-choice identifications are proved. -/
theorem trace_cluster_component_hull_eq_support (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) {r : ℕ} (gamma : Fin r → B.curves.Primitive)
    (c : WP.Critical.ShortConfiguration.CurveCluster B gamma)
    (P : SupportingPieceData B (WP.Critical.ShortConfiguration.clusterPrimitives B gamma c))
    (p : UpperHalfPlane) (hp : p ∈ B.surface.project ⁻¹'
      carrier B (WP.Critical.ShortConfiguration.clusterPrimitives B gamma c)) :
    B.surface.project '' interior (closedGeodesicHull
      (connectedComponentIn (B.surface.project ⁻¹' ⋃ i, B.curves.trace (gamma i)) p))=
        P.piece.point '' intrinsicInterior P.piece.model := by
  rw [trace_cluster_component_eq B hc gamma c p hp]
  let F := WP.Critical.ShortConfiguration.clusterPrimitives B gamma c
  let q : B.surface.project ⁻¹' carrier B F := ⟨p,hp⟩
  have he := carrier_component_eq_componentIn B F (ConnectedComponents.mk q) q rfl
  change liftedCarrierComponent B F (ConnectedComponents.mk q)=
    connectedComponentIn (B.surface.project ⁻¹' carrier B F) p at he
  rw [←he]
  exact component_hull_eq_support B hc F
    (WP.Critical.ShortConfiguration.clusterPrimitives_preconnected B gamma c) P (ConnectedComponents.mk q)

end WP.V5.Local.GraphOrbits
