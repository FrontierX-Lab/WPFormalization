import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.BoundaryGraphValence
import Vendor.PlanarJordan.Schoenflies.Graph.Tree

/-! A finite boundary graph with the actual interval neighborhoods contains a cycle. -/

noncomputable section

open Set
open scoped Graph

namespace WP.V5.Stage1.FGCore

open WP.Topology.RationalNativeGraph

variable {X V J : Type} [TopologicalSpace X]

/-- Same vertices, same edges, and literal endpoints of the actual graph. -/
def boundaryIncidenceGraph (d : Data X V J) : Graph V J where
  vertexSet := univ
  IsLink j u v := (u = start d j ∧ v = finish d j) ∨
    (u = finish d j ∧ v = start d j)
  isLink_symm := by
    intro j _
    constructor
    intro u v h
    exact h.elim (fun h => Or.inr h.symm) fun h => Or.inl h.symm
  eq_or_eq_of_isLink_of_isLink := by
    intro j x y u v h h'
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
      rcases h' with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact Or.inl (hx.trans hu.symm)
    · exact Or.inr (hx.trans hv.symm)
    · exact Or.inr (hx.trans hv.symm)
    · exact Or.inl (hx.trans hu.symm)
  left_mem_of_isLink := fun {_ _ _} _ => mem_univ _

theorem boundaryIncidenceGraph_inc_iff (d : Data X V J) (e : J) (v : V) :
    (boundaryIncidenceGraph d).Inc e v ↔ start d e = v ∨ finish d e = v := by
  constructor
  · rintro ⟨w,h⟩
    rcases h with h | h
    · exact Or.inl h.1.symm
    · exact Or.inr h.1.symm
  · rintro (h | h)
    · exact ⟨finish d e,Or.inl ⟨h.symm,rfl⟩⟩
    · exact ⟨start d e,Or.inr ⟨h.symm,rfl⟩⟩

/-- The original finite graph is forced to have a cycle when it covers
a nonempty one-manifold by embedded arcs. This uses the no-leaf theorem
and the genuine longest-path criterion for the same multigraph. -/
theorem finite_boundary_graph_contains_cycle [T2Space X] [Finite V] [Finite J]
    [Nonempty X] (d : Data X V J) (hCarrier : d.carrier = univ)
    (hEdge : ∀ j, Function.Injective (d.arc j))
    (hArcs : ∀ x : X, ∃ a : C(unitInterval,X), Function.Injective a ∧ x ∈ a '' Ioo 0 1) :
    ∃ e : J, (boundaryIncidenceGraph d).LiesOnCycle e := by
  classical
  let G := boundaryIncidenceGraph d
  let : G.Finite := ⟨Set.toFinite _,Set.toFinite _⟩
  have hV : V(G).Nonempty := by
    let x := Classical.arbitrary X
    have hx : x ∈ range d.vertex ∪ ⋃ j, range (d.arc j) := by
      rw [d.cover,hCarrier]
      exact mem_univ _
    rcases hx with ⟨v,_⟩ | h
    · exact ⟨v,mem_univ _⟩
    · obtain ⟨j,_⟩ := mem_iUnion.mp h
      exact ⟨start d j,mem_univ _⟩
  by_contra! hNone
  have hA : G.IsAcyclic := fun j _ => hNone j
  obtain ⟨v,hv⟩ := hV
  obtain ⟨u,w,P,hP,hLong⟩ := Graph.exists_longest_path hv
  obtain ⟨i,j,hij,hi,hj⟩ :=
    native_graph_vertex_has_two_incident_edges d hCarrier hEdge hArcs u
  have hi' : G.Inc i u := (boundaryIncidenceGraph_inc_iff d i u).mpr hi
  have hj' : G.Inc j u := (boundaryIncidenceGraph_inc_iff d j u).mpr hj
  have hLeaf := hA.longest_path_source_is_leaf hP hLong hi'
  obtain ⟨_,_,hUnique⟩ := hLeaf.existsUnique_inc
  exact hij ((hUnique i hi').trans (hUnique j hj').symm)

end WP.V5.Stage1.FGCore
