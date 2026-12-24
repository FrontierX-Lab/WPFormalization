import Papers.WP.Proof.Local.GraphOrbits.WholeTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.GraphOrbits
open WP.V5.Local.ClusterHulls WP.V5.Local.BoundaryWords WP.V5.Local.NativeWordHull
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Every actual upstairs connected component of a nonempty connected
finite primitive trace graph covers that WHOLE graph. No network, path
component dictionary, graph-covering transitivity, or desired support field
is assumed: finite compact whole-trace partitions prove surjectivity. -/
theorem component_project_image (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F)) :
    B.surface.project '' liftedCarrierComponent B F c=carrier B F := by
  let C := liftedCarrierComponent B F c
  let Y := B.surface.project '' C
  let I := F.filter (fun gamma => B.curves.trace gamma ⊆ Y)
  have hI : ∀ x ∈ carrier B I, x ∈ Y := by
    intro x hx
    obtain ⟨gamma,hg,hxg⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hg).2 hxg
  have hO : ∀ x ∈ carrier B (F \ I), x ∉ Y := by
    intro x hx hxY
    obtain ⟨gamma,hg,hxg⟩ := mem_iUnion₂.mp hx
    obtain ⟨hgF,hgNI⟩ := Finset.mem_sdiff.mp hg
    apply hgNI
    exact Finset.mem_filter.mpr ⟨hgF,component_image_contains_trace B hc F c gamma hgF ⟨x,hxg,hxY⟩⟩
  have hUnion : carrier B I ∪ carrier B (F \ I)=carrier B F := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨g,hg,hxg⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨g,(Finset.mem_filter.mp hg).1,hxg⟩
      · obtain ⟨g,hg,hxg⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨g,(Finset.mem_sdiff.mp hg).1,hxg⟩
    · intro hx
      obtain ⟨g,hg,hxg⟩ := mem_iUnion₂.mp hx
      by_cases hi : g ∈ I
      · exact Or.inl (mem_iUnion₂.mpr ⟨g,hi,hxg⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨g,Finset.mem_sdiff.mpr ⟨hg,hi⟩,hxg⟩)
  have hClopen : IsClopen {p : carrier B F | p.val ∈ Y} :=
    compact_partition_image_clopen id continuous_id (carrier B I) (carrier B (F \ I))
      (carrier_isCompact B I) (carrier_isCompact B (F \ I)) (carrier B F) Y
      (by simpa only [image_id] using hUnion) hI hO
  let : PreconnectedSpace (carrier B F) := isPreconnected_iff_preconnectedSpace.mp hConnected
  obtain ⟨p,hpY⟩ := component_image_nonempty B F c
  have hYsub : Y ⊆ carrier B F := by
    rintro _ ⟨q,hq,rfl⟩
    exact hq.1
  have hSub : (univ : Set (carrier B F)) ⊆ {p : carrier B F | p.val ∈ Y} :=
    isPreconnected_univ.subset_isClopen hClopen ⟨⟨p,hYsub hpY⟩,mem_univ _,hpY⟩
  exact Subset.antisymm hYsub (fun p hp => hSub (mem_univ (⟨p,hp⟩ : carrier B F)))

end WP.V5.Local.GraphOrbits
