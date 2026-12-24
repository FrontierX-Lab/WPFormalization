import Papers.WP.Proof.Local.BoundaryWords.Projection
import Papers.WP.Proof.Local.BoundaryWords.TracePartition
import Papers.WP.Proof.Local.SupportConjugation.FullSupport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation

/-- The REAL interior part is clopen in the literal domain-restricted
upstairs finite geodesic graph. Continuity is used only on the true domain. -/
theorem upstairs_interior_clopen (B : BorderedGeometry.{u,v}) (F : Finset B.curves.Primitive) :
    IsClopen {z : upstairsGraph B.surface (carrier B F) | z.val ∈ interior B.surface.domain} := by
  let U := upstairsGraph B.surface (carrier B F)
  let incl : U → B.surface.domain := fun z => ⟨z.val,z.property.1⟩
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  let p : U → carrier B F := fun z => ⟨B.surface.project z.val,z.property.2⟩
  have hp : Continuous p :=
    ((sourceProjection_domain_lipschitz B.surface).continuous.comp hIncl).subtype_mk _
  have hClopen := (interiorTraceGraph_clopen_in_carrier B F).preimage hp
  have he : p ⁻¹' {q : carrier B F | q.val ∈ interiorTraceGraph B F}=
      {z : U | z.val ∈ interior B.surface.domain} := by
    ext z
    change B.surface.project z.val ∈ interiorTraceGraph B F ↔ z.val ∈ interior B.surface.domain
    rw [interiorTraceGraph_eq_inter]
    constructor
    · exact fun h => (source_project_mem_interior_iff B.surface z.val z.property.1).mp h.2
    · exact fun hz => ⟨z.property.2,(source_project_mem_interior_iff B.surface z.val z.property.1).mpr hz⟩
  rw [he] at hClopen
  exact hClopen

/-- A whole actual upstairs connected graph component stays in the true
core interior or in its true frontier. This is a proved finite-graph fact. -/
theorem upstairs_component_interior_or_frontier
    (B : BorderedGeometry.{u,v}) (F : Finset B.curves.Primitive) (p : ℍ)
    (hp : p ∈ upstairsGraph B.surface (carrier B F)) :
    connectedComponentIn (upstairsGraph B.surface (carrier B F)) p ⊆ interior B.surface.domain ∨
      connectedComponentIn (upstairsGraph B.surface (carrier B F)) p ⊆ frontier B.surface.domain := by
  let U := upstairsGraph B.surface (carrier B F)
  let x : U := ⟨p,hp⟩
  let I : Set U := {z | z.val ∈ interior B.surface.domain}
  have hC : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
  by_cases hMeet : (connectedComponent x ∩ I).Nonempty
  · left
    have hSub := hC.subset_isClopen (upstairs_interior_clopen B F) hMeet
    intro z hz
    rw [connectedComponentIn_eq_image hp] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    exact hSub hq
  · right
    intro z hz
    have hzU := connectedComponentIn_subset (upstairsGraph B.surface (carrier B F)) p hz
    have hzNI : z ∉ interior B.surface.domain := by
      intro hzI
      rw [connectedComponentIn_eq_image hp] at hz
      obtain ⟨q,hq,rfl⟩ := hz
      exact hMeet ⟨q,hq,hzI⟩
    rw [B.surface.domain_closed.frontier_eq]
    exact ⟨hzU.1,hzNI⟩

/-- At an interior graph point, restricting the graph to the real source
interior leaves its ENTIRE actual upstairs connected component unchanged. -/
theorem upstairs_component_eq_interior
    (B : BorderedGeometry.{u,v}) (F : Finset B.curves.Primitive) (p : ℍ)
    (hp : p ∈ upstairsGraph B.surface (carrier B F)) (hpI : p ∈ interior B.surface.domain) :
    connectedComponentIn (upstairsGraph B.surface (carrier B F)) p=
      connectedComponentIn (interior B.surface.domain ∩ B.surface.project ⁻¹' carrier B F) p := by
  have hInside : connectedComponentIn (upstairsGraph B.surface (carrier B F)) p ⊆ interior B.surface.domain := by
    rcases upstairs_component_interior_or_frontier B F p hp with hi | hf
    · exact hi
    · exact False.elim ((hf (mem_connectedComponentIn hp)).2 hpI)
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp)
    intro z hz
    exact ⟨hInside hz,(connectedComponentIn_subset _ _ hz).2⟩
  · apply connectedComponentIn_mono p
    intro z hz
    exact ⟨interior_subset hz.1,hz.2⟩

end WP.V5.Local.BoundaryWords
