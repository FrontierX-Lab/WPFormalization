import Papers.WP.Proof.Local.TwoRootFixedEdgeRigidity.Incidence

/-! A connected fixed-edge graph with at least THREE vertices has no
nontrivial vertex motion. This does not suppress permitted loop flips. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.PairRigidity
open WP.External WP.V5.Stage1.TwoRootContraction
variable {n r : ℕ} (D : MulticurveCutData n r)

theorem connected_three_vertices_fixed (hc : D.ConnectedWithin Finset.univ)
    (h3 : 3≤D.components) (I : D.Isomorphism D) (a : Fin D.components) : I.vertexEquiv a=a:=by
  by_contra ha
  let b:=I.vertexEquiv a
  have hba : b≠a:=ha
  obtain ⟨q,hq,_⟩:=connected_subset_outgoing_side D hc {a} ⟨a,by simp⟩ b (by simpa using hba)
  have hqa : D.edgeVertex q=a:=by simpa using hq
  have hfb : I.vertexEquiv b=a:=(other_endpoint_of_moved D I a ha q hqa).2
  have hmb : I.vertexEquiv b≠b:=by rw [hfb];exact hba.symm
  have hreach (v : Fin D.components)
      (hp : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) a v) : v=a ∨ v=b:=by
    induction hp with
    | refl=>exact Or.inl rfl
    | @tail v z _ hvz ih=>
      rcases ih with hv|hv
      · subst v
        exact Or.inr (adjacent_vertex_of_moved D I a z ha hvz)
      · subst v
        exact Or.inl ((adjacent_vertex_of_moved D I b z hmb hvz).trans hfb)
  have hsub : (Finset.univ : Finset (Fin D.components))⊆{a,b}:=by
    intro v _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      hreach v (hc.2 a (Finset.mem_univ _) v (Finset.mem_univ _))
  have hcard : D.components≤2:=by
    calc
      D.components=(Finset.univ : Finset (Fin D.components)).card:=by simp
      _≤({a,b} : Finset (Fin D.components)).card:=Finset.card_le_card hsub
      _≤2:=by simp [hba.symm]
  omega

/-- Both ordered roots (and all exterior vertices) are fixed. Edge labels
remain individual and loop flips have not been discarded or divided out. -/
theorem connected_three_vertexEquiv_eq_refl (hc : D.ConnectedWithin Finset.univ)
    (h3 : 3≤D.components) (I : D.Isomorphism D) : I.vertexEquiv=Equiv.refl (Fin D.components):=by
  apply Equiv.ext
  exact connected_three_vertices_fixed D hc h3 I

end WP.V5.Stage1.PairRigidity
