import Papers.WP.Proof.Local.EnclosingCarrierRecord.ConnectedCatalogue
import Papers.WP.Proof.Local.BoundedCarrierCounting.Counts
import Papers.WP.Proof.Local.SupportCreator.Images
import Papers.WP.Proof.Critical.PantsClusterBoundaryCard

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.EnclosingRecord
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local.SupportConjugation
open WP.Critical.ShortConfiguration WP.FiniteIntersectionClusters
open WP.V5.Stage1.BoundedCarrierCount
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (SP : SupportingPieceClassics B hc)

/-- A connected original finite catalogue is the ENTIRE catalogue of its
actual unique intersection cluster, including nonsimple singleton cases. -/
theorem connected_catalogue_has_full_cluster (F : Finset B.curves.Primitive)
    (hF : F.Nonempty) (hconn : IsPreconnected (carrier B F)) :
    ∃c : CurveCluster B (finiteCatalogCurve B F),clusterPrimitives B (finiteCatalogCurve B F) c=F :=by
  let gamma:=finiteCatalogCurve B F
  let W:=traceFamily B gamma
  have hmem (i : Fin F.card) : gamma i∈F:=(F.equivFin.symm i).property
  have htotal : (⋃i,W i)=carrier B F:=by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hpi⟩:=mem_iUnion.mp hp
      exact mem_iUnion₂.mpr ⟨gamma i,hmem i,hpi⟩
    · intro hp
      obtain ⟨g,hg,hpg⟩:=mem_iUnion₂.mp hp
      let i:=F.equivFin ⟨g,hg⟩
      have he : gamma i=g:=congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨g,hg⟩)
      exact mem_iUnion.mpr ⟨i,by change p∈B.curves.trace (gamma i);rwa [he]⟩
  let i0 : Fin F.card:=⟨0,hF.card_pos⟩
  let c:=cluster W i0
  have hcl (i : Fin F.card) : cluster W i=c:=
    compact_family_cluster_unique W (fun i=>primitive_trace_nonempty B (gamma i))
      (fun i=>WP.Critical.PantsCluster.primitive_trace_isCompact B (gamma i))
      (htotal.symm ▸ hconn) _ _
  refine ⟨c,?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hg
    exact hmem i
  · intro hg
    let i:=F.equivFin ⟨g,hg⟩
    exact Finset.mem_image.mpr ⟨i,(mem_members W c i).mpr (hcl i),
      congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨g,hg⟩)⟩

/-- ANY genuine minimal support of a connected nonannular finite catalogue
belongs to the ORIGINAL physical CarrierImage family for the fixed creator.
Minimality proves equality; no creator/metric equality is assumed. -/
theorem actual_support_mem_carrier_family (F : Finset B.curves.Primitive)
    (hF : F.Nonempty) (hconn : IsPreconnected (carrier B F))
    (hNon : 2≤F.card ∨ ∃g∈F,¬SimpleTrace B g) (P : SupportingPieceData B F) :
    P.piece.point '' intrinsicInterior P.piece.model∈allFilledImages B hc SP :=by
  obtain ⟨c,hcF⟩:=connected_catalogue_has_full_cluster B F hF hconn
  have hn : 2≤(clusterPrimitives B (finiteCatalogCurve B F) c).card ∨
      ∃g∈clusterPrimitives B (finiteCatalogCurve B F) c,¬SimpleTrace B g:=by rwa [hcF]
  let Q:=SP.support _ (clusterPrimitives_nonempty B _ c) (clusterPrimitives_preconnected B _ c) hn
  refine ⟨F,c,hn,?_⟩
  apply Subset.antisymm
  · exact P.minimal Q.piece Q.region Q.boundary (fun g hg=>Q.contains g (hcF.symm ▸ hg))
  · exact Q.minimal P.piece P.region P.boundary (fun g hg=>P.contains g (hcF ▸ hg))

/-- The genuine bounded minimal support enters the SAME actual pool used
by the proved WP count, without an arbitrary isomorphic carrier index. -/
theorem actual_support_has_bounded_carrier_record (F : Finset B.curves.Primitive)
    (hF : F.Nonempty) (hconn : IsPreconnected (carrier B F))
    (hNon : 2≤F.card ∨ ∃g∈F,¬SimpleTrace B g) (P : SupportingPieceData B F)
    (A W : ℝ) (hA : P.piece.model.surface.area univ≤ENNReal.ofReal A)
    (hW : boundaryLength P.piece.boundary≤W) :
    ∃Y : PhysicalBoundedCarrier B hc SP A W,Y.val.val=P.piece.point '' intrinsicInterior P.piece.model :=by
  exact ⟨⟨⟨_,actual_support_mem_carrier_family B hc SP F hF hconn hNon P⟩,
    P.piece,P.region,P.boundary,rfl,hA,hW⟩,rfl⟩

end WP.V5.Stage1.EnclosingRecord
