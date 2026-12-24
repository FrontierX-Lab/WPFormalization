import Papers.WP.Proof.Local.BoundaryWords.SourceTraces
import Papers.WP.Proof.External.ShortSupportingPieceGeometry

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (F : Finset B.curves.Primitive)

def interiorCatalog : Finset B.curves.Primitive :=
  F.filter (fun gamma => B.curves.trace gamma ⊆ intrinsicInterior B)

def interiorTraceGraph : Set B.surface.Point := carrier B (interiorCatalog B F)
def boundaryTraceGraph : Set B.surface.Point := carrier B (F \ interiorCatalog B F)

lemma carrier_isCompact : IsCompact (carrier B F) :=
  F.isCompact_biUnion fun gamma _hg => primitiveTrace_isCompact B gamma

lemma interiorTraceGraph_subset : interiorTraceGraph B F ⊆ intrinsicInterior B := by
  intro p hp
  obtain ⟨gamma,hgamma,hp⟩ := Set.mem_iUnion₂.mp hp
  exact (Finset.mem_filter.mp hgamma).2 hp

lemma boundaryTraceGraph_subset : boundaryTraceGraph B F ⊆ intrinsicBoundary B := by
  intro p hp
  obtain ⟨gamma,hgamma,hp⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨hgF,hgNI⟩ := Finset.mem_sdiff.mp hgamma
  have hNI : ¬B.curves.trace gamma ⊆ intrinsicInterior B := by
    intro hI
    exact hgNI (Finset.mem_filter.mpr ⟨hgF,hI⟩)
  exact ((primitiveTrace_interior_or_boundary B gamma).resolve_left hNI) hp

lemma carrier_partition : carrier B F=interiorTraceGraph B F ∪ boundaryTraceGraph B F := by
  ext p
  constructor
  · intro hp
    obtain ⟨gamma,hg,hp⟩ := Set.mem_iUnion₂.mp hp
    by_cases hi : gamma ∈ interiorCatalog B F
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨gamma,hi,hp⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨gamma,Finset.mem_sdiff.mpr ⟨hg,hi⟩,hp⟩)
  · rintro (hp | hp)
    · obtain ⟨gamma,hg,hp⟩ := Set.mem_iUnion₂.mp hp
      exact Set.mem_iUnion₂.mpr ⟨gamma,(Finset.mem_filter.mp hg).1,hp⟩
    · obtain ⟨gamma,hg,hp⟩ := Set.mem_iUnion₂.mp hp
      exact Set.mem_iUnion₂.mpr ⟨gamma,(Finset.mem_sdiff.mp hg).1,hp⟩

lemma interior_boundary_graph_disjoint : Disjoint (interiorTraceGraph B F) (boundaryTraceGraph B F) :=
  (intrinsicInterior_disjoint_intrinsicBoundary B).mono
    (interiorTraceGraph_subset B F) (boundaryTraceGraph_subset B F)

lemma interiorTraceGraph_isClosed : IsClosed (interiorTraceGraph B F) :=
  (carrier_isCompact B (interiorCatalog B F)).isClosed
lemma boundaryTraceGraph_isClosed : IsClosed (boundaryTraceGraph B F) :=
  (carrier_isCompact B (F \ interiorCatalog B F)).isClosed

/-- The interior trace subgraph is clopen WITHIN the original actual finite
geodesic graph. This is proved by its disjoint compact trace partition. -/
theorem interiorTraceGraph_clopen_in_carrier :
    IsClopen {p : carrier B F | p.val ∈ interiorTraceGraph B F} := by
  constructor
  · exact (interiorTraceGraph_isClosed B F).preimage continuous_subtype_val
  · have he : {p : carrier B F | p.val ∈ interiorTraceGraph B F}=
        ({p : carrier B F | p.val ∈ boundaryTraceGraph B F})ᶜ := by
      ext p
      change p.val ∈ interiorTraceGraph B F ↔ p.val ∉ boundaryTraceGraph B F
      have hp : p.val ∈ interiorTraceGraph B F ∪ boundaryTraceGraph B F :=
        (carrier_partition B F).subset p.property
      constructor
      · exact fun hi hb => Set.disjoint_left.mp (interior_boundary_graph_disjoint B F) hi hb
      · exact fun hb => hp.resolve_right hb
    rw [he]
    exact ((boundaryTraceGraph_isClosed B F).preimage continuous_subtype_val).isOpen_compl

lemma interiorTraceGraph_eq_inter :
    interiorTraceGraph B F=carrier B F ∩ intrinsicInterior B := by
  ext p
  constructor
  · intro hp
    refine ⟨?_,interiorTraceGraph_subset B F hp⟩
    rw [carrier_partition]
    exact Or.inl hp
  · rintro ⟨hp,hpI⟩
    rw [carrier_partition] at hp
    rcases hp with hp | hp
    · exact hp
    · exact False.elim (Set.disjoint_left.mp (intrinsicInterior_disjoint_intrinsicBoundary B)
        hpI (boundaryTraceGraph_subset B F hp))

end WP.V5.Local.BoundaryWords
