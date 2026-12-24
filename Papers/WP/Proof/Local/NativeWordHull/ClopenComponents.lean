import Papers.WP.Proof.Local.NativeWordHull.CompactImage

noncomputable section
set_option autoImplicit false
universe u
open Set
namespace WP.V5.Local.NativeWordHull

lemma graph_component_subset_clopen {X : Type u} [TopologicalSpace X]
    (G U : Set X) (hClopen : IsClopen {x : G | x.val ∈ U})
    (p : X) (hpG : p ∈ G) (hpU : p ∈ U) : connectedComponentIn G p ⊆ U := by
  have hSub : connectedComponent (⟨p,hpG⟩ : G) ⊆ {x : G | x.val ∈ U} :=
    isPreconnected_connectedComponent.subset_isClopen hClopen
      ⟨⟨p,hpG⟩,mem_connectedComponent,hpU⟩
  intro x hx
  rw [connectedComponentIn_eq_image hpG] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  exact hSub hq

/-- An actual connected graph component meeting one component of a clopen
support stays entirely in that same support component. -/
theorem graph_component_eq_inter_component {X : Type u} [TopologicalSpace X]
    (G U : Set X) (hClopen : IsClopen {x : G | x.val ∈ U})
    (q p : X) (hpG : p ∈ G) (hpR : p ∈ connectedComponentIn U q) :
    connectedComponentIn G p=connectedComponentIn (connectedComponentIn U q ∩ G) p := by
  have hpU := connectedComponentIn_subset U q hpR
  have hSubU := graph_component_subset_clopen G U hClopen p hpG hpU
  have hSubR : connectedComponentIn G p ⊆ connectedComponentIn U q := by
    rw [connectedComponentIn_eq hpR]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpG) hSubU
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hpG)
    exact fun _ hx => ⟨hSubR hx,connectedComponentIn_subset G p hx⟩
  · exact connectedComponentIn_mono p inter_subset_right

end WP.V5.Local.NativeWordHull
