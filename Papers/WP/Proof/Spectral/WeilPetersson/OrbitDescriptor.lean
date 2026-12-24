import Papers.WP.Proof.Spectral.WeilPetersson.OrbitBlock

/-! Forming the coarse labelled cut graph and realizing its deletion map. -/

noncomputable section
set_option autoImplicit false
open Function Finset

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D : MulticurveCutData n r} {ι : Fin q ↪ Fin r}

namespace DeletedPartition

variable (p : DeletedPartition D ι)

def coarse : MulticurveCutData n q where
  components := p.size
  genus c := (∑ a ∈ p.block c, D.genus a) + (p.removed c).card + 1 - (p.block c).card
  cuspVertex j := p.parent (D.cuspVertex j)
  edgeVertex e := p.parent (D.edgeVertex (ι e.1,e.2))

theorem coarse_genus (c : Fin p.size) :
    p.coarse.genus c + (p.block c).card =
      (∑ a ∈ p.block c, D.genus a) + (p.removed c).card + 1 := by
  apply Nat.sub_add_cancel
  have := p.block_card_le c
  omega

def gluing : D.Gluing ι p.coarse where
  vertexMap := p.parent
  vertex_surjective := p.onto
  flip _ := false
  cusp_eq _ := rfl
  edge_eq _ _ := rfl
  deleted_same_vertex := p.deleted_eq
  fiber_connected a b := (p.same a b).mp
  genus_euler := p.coarse_genus

private theorem adjacent_projects {a b : Fin D.components}
    (h : D.AdjacentWithin univ a b) :
    Relation.ReflTransGen (p.coarse.AdjacentWithin univ) (p.parent a) (p.parent b) := by
  obtain ⟨_,_,e,he⟩ := h
  by_cases hr : e ∈ Set.range ι
  · obtain ⟨i,rfl⟩ := hr
    apply Relation.ReflTransGen.single
    refine ⟨mem_univ _,mem_univ _,i,?_⟩
    rcases he with h|h
    · exact Or.inl ⟨congrArg p.parent h.1,congrArg p.parent h.2⟩
    · exact Or.inr ⟨congrArg p.parent h.1,congrArg p.parent h.2⟩
  have heq := (p.same a b).mpr (.single ⟨e,hr,he⟩)
  rw [heq]
  exact .refl

theorem coarse_connected (h : D.ConnectedWithin univ) :
    p.coarse.ConnectedWithin univ := by
  obtain ⟨⟨v,_⟩,hh⟩ := h
  refine ⟨⟨p.parent v,mem_univ _⟩,?_⟩
  intro i hi j hj
  clear hi hj
  obtain ⟨a,rfl⟩ := p.onto i
  obtain ⟨b,rfl⟩ := p.onto j
  have hab := hh a (mem_univ _) b (mem_univ _)
  induction hab with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (p.adjacent_projects hstep)

end DeletedPartition

end WP.External.MulticurveCutData
