import Papers.WP.Proof.Local.ConnectedCarrier.Clusters
import Papers.WP.Proof.Local.SupportCreator.Images
import Papers.WP.Proof.Local.GraphOrbits.ClusterComponents

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v
namespace WP.V5.Stage1.ConnectedCarrier
open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.SupportConjugation WP.FiniteIntersectionClusters
open WP.V5.Local.ClusterHulls
open scoped Classical

/-- A connected original finite primitive catalogue is exactly ONE of the
original curve clusters, not an invented carrier catalogue. -/
theorem connected_catalogue_has_whole_cluster (B : BorderedGeometry.{u,v})
    (F : Finset B.curves.Primitive) (hF : F.Nonempty)
    (hconn : IsPreconnected (WP.External.ShortSupportingPieceGeometry.carrier B F)) :
    ∃ c : CurveCluster B (finiteCatalogCurve B F),
      clusterPrimitives B (finiteCatalogCurve B F) c=F := by
  let gamma := finiteCatalogCurve B F
  have hmem (i : Fin F.card) : gamma i ∈ F := (F.equivFin.symm i).property
  have hex (d : B.curves.Primitive) (hd : d ∈ F) : ∃ i, gamma i=d := by
    refine ⟨F.equivFin ⟨d,hd⟩,?_⟩
    simp only [gamma,finiteCatalogCurve,Equiv.symm_apply_apply]
  have hu : (⋃ i, traceFamily B gamma i)=WP.External.ShortSupportingPieceGeometry.carrier B F := by
    ext x
    simp only [traceFamily,WP.External.ShortSupportingPieceGeometry.carrier,mem_iUnion]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨gamma i,hmem i,hx⟩
    · rintro ⟨d,hd,hx⟩
      obtain ⟨i,rfl⟩ := hex d hd
      exact ⟨i,hx⟩
  have hm (c : CurveCluster B gamma) : members (traceFamily B gamma) c=Finset.univ :=
    connected_finite_family_members_univ (traceFamily B gamma)
      (fun i => WP.V5.Local.BoundaryWords.primitiveTrace_isCompact B (gamma i))
      (fun i => WP.Critical.ShortConfiguration.primitive_trace_nonempty B (gamma i))
      (hu ▸ hconn) c
  obtain ⟨d,hd⟩ := hF
  obtain ⟨i,_hi⟩ := hex d hd
  refine ⟨cluster (traceFamily B gamma) i,?_⟩
  unfold clusterPrimitives
  rw [hm]
  ext d
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,hi⟩ => hi ▸ hmem i,hex d⟩

/-- Every actual normal minimal support of a connected nonannular finite
catalogue belongs to the ORIGINAL countable CarrierImage family. The image
identity is derived from both minimality clauses, not assumed. -/
theorem supporting_piece_image_mem_allFilledImages (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (SP : SupportingPieceClassics B hc)
    (F : Finset B.curves.Primitive) (hF : F.Nonempty)
    (hconn : IsPreconnected (WP.External.ShortSupportingPieceGeometry.carrier B F))
    (hNon : 2 ≤ F.card ∨ ∃ d ∈ F, ¬SimpleTrace B d) (P : SupportingPieceData B F) :
    P.piece.point '' intrinsicInterior P.piece.model ∈ allFilledImages B hc SP := by
  obtain ⟨c,hcF⟩ := connected_catalogue_has_whole_cluster B F hF hconn
  have hn : 2 ≤ (clusterPrimitives B (finiteCatalogCurve B F) c).card ∨
      ∃ d ∈ clusterPrimitives B (finiteCatalogCurve B F) c, ¬SimpleTrace B d := by
    simpa only [hcF] using hNon
  let Q := SP.support _ (clusterPrimitives_nonempty B _ c) (clusterPrimitives_preconnected B _ c) hn
  refine ⟨F,c,hn,?_⟩
  change P.piece.point '' intrinsicInterior P.piece.model=Q.piece.point '' intrinsicInterior Q.piece.model
  apply Set.Subset.antisymm (P.minimal Q.piece Q.region Q.boundary ?_)
    (Q.minimal P.piece P.region P.boundary ?_)
  · simpa only [hcF] using Q.contains
  · simpa only [hcF] using P.contains

end WP.V5.Stage1.ConnectedCarrier
