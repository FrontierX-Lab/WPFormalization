import Papers.WP.Proof.External.MulticurveRestrictionGeometry
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! The actual coarsened descriptor is determined by the removed edges
and their connected groups of fine vertices. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

open Set Function
open scoped BigOperators

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D D' : MulticurveCutData n r} {A B : MulticurveCutData n q}
  {I : Fin q ↪ Fin r}

/-- A gluing identifies precisely the paths along deleted original edges. -/
theorem Gluing.vertex_eq_iff_deleted (G : D.Gluing I A) (v w : Fin D.components) :
    G.vertexMap v = G.vertexMap w ↔
      Relation.ReflTransGen (D.DeletedAdjacent I) v w := by
  refine ⟨G.fiber_connected v w,fun h => ?_⟩
  induction h with
  | refl => rfl
  | tail _ hStep ih =>
    obtain ⟨e,he,h | h⟩ := hStep
    · exact ih.trans (h.1 ▸ h.2 ▸ G.deleted_same_vertex e he)
    · exact ih.trans (h.1 ▸ h.2 ▸ (G.deleted_same_vertex e he).symm)

/-- Two exact gluings of the same labelled fine diagram are isomorphic,
taking each actual fine vertex to the same coarse parent under both gluings. -/
theorem Gluing.coarse_isomorphism_preserves_parent_map (G : D.Gluing I A) (H : D.Gluing I B) :
    ∃ a : A.Isomorphism B,
      (∀ (v : Fin D.components), a.vertexEquiv (G.vertexMap v) = H.vertexMap v) ∧
      ∀ i, a.flip i = (G.flip i ^^ H.flip i) := by
  classical
  let s : Fin A.components → Fin D.components := fun c => (G.vertex_surjective c).choose
  have hs (c : Fin A.components) : G.vertexMap (s c) = c := (G.vertex_surjective c).choose_spec
  have hf (v w : Fin D.components) : G.vertexMap v = G.vertexMap w ↔ H.vertexMap v = H.vertexMap w :=
    (G.vertex_eq_iff_deleted v w).trans (H.vertex_eq_iff_deleted v w).symm
  let p := H.vertexMap ∘ s
  have hp (v : Fin D.components) : p (G.vertexMap v) = H.vertexMap v :=
    (hf (s (G.vertexMap v)) v).mp (hs (G.vertexMap v))
  let e : Fin A.components ≃ Fin B.components := Equiv.ofBijective p
    ⟨fun u v h => (hs u).symm.trans (((hf (s u) (s v)).mpr h).trans (hs v)),
      fun v => by obtain ⟨w,rfl⟩ := H.vertex_surjective v; exact ⟨G.vertexMap w,hp w⟩⟩
  have he (v : Fin D.components) : e (G.vertexMap v) = H.vertexMap v := hp v
  refine ⟨⟨e,fun i => G.flip i ^^ H.flip i,?_,?_,?_⟩,he,fun _ => rfl⟩
  · intro c
    have hFiber : Finset.univ.filter (fun v => H.vertexMap v = e c) =
        Finset.univ.filter (fun v => G.vertexMap v = c) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ←he]
      exact e.injective.eq_iff
    have hEdges : Finset.univ.filter (fun i => i ∉ range I ∧ H.vertexMap (D.edgeVertex (i,0)) = e c) =
        Finset.univ.filter (fun i => i ∉ range I ∧ G.vertexMap (D.edgeVertex (i,0)) = c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ←he, e.injective.eq_iff]
    have hH := H.genus_euler (e c)
    rw [hFiber,hEdges] at hH
    exact Nat.add_right_cancel (hH.trans (G.genus_euler c).symm)
  · intro i
    rw [G.cusp_eq,H.cusp_eq,he]
  · intro i j
    rw [G.edge_eq,H.edge_eq,he]
    cases hG : G.flip i <;> cases hH : H.flip i <;> simp_all

/-- Two exact gluings of the same labelled fine diagram are isomorphic,
including the genus at each coarse chamber and its retained side labels. -/
theorem Gluing.coarse_isomorphism (G : D.Gluing I A) (H : D.Gluing I B) :
    Nonempty (A.Isomorphism B) := by
  obtain ⟨a,_⟩ := G.coarse_isomorphism_preserves_parent_map H
  exact ⟨a⟩

private theorem deleted_adjacent_relabel (a : D.Isomorphism D') {v w : Fin D.components}
    (h : D.DeletedAdjacent I v w) :
    D'.DeletedAdjacent I (a.vertexEquiv v) (a.vertexEquiv w) := by
  obtain ⟨i,hi,h | h⟩ := h
  · obtain ⟨rfl,rfl⟩ := h
    refine ⟨i,hi,?_⟩
    cases h : a.flip i
    · exact Or.inl ⟨by simpa only [h,Bool.false_eq_true,ite_false] using (a.edge_eq i 0).symm,
        by simpa only [h,Bool.false_eq_true,ite_false] using (a.edge_eq i 1).symm⟩
    · exact Or.inr ⟨by simpa [h] using (a.edge_eq i 0).symm,by simpa [h] using (a.edge_eq i 1).symm⟩
  · obtain ⟨rfl,rfl⟩ := h
    refine ⟨i,hi,?_⟩
    cases h : a.flip i
    · exact Or.inr ⟨by simpa only [h,Bool.false_eq_true,ite_false] using (a.edge_eq i 1).symm,
        by simpa only [h,Bool.false_eq_true,ite_false] using (a.edge_eq i 0).symm⟩
    · exact Or.inl ⟨by simpa [h] using (a.edge_eq i 1).symm,by simpa [h] using (a.edge_eq i 0).symm⟩

/-- The full exact gluing transports through an original labelled
isomorphism of the fine diagrams. -/
def Gluing.relabelFine (a : D.Isomorphism D') (G : D'.Gluing I A) : D.Gluing I A := by
  classical
  let p := G.vertexMap ∘ a.vertexEquiv
  have hSide (i : Fin r) (h : i ∉ range I) (j : Fin 2) :
      p (D.edgeVertex (i,j)) = G.vertexMap (D'.edgeVertex (i,j)) := by
    change G.vertexMap (a.vertexEquiv (D.edgeVertex (i,j))) = _
    rw [a.edge_eq]
    cases he : a.flip i <;> fin_cases j <;>
      simp [G.deleted_same_vertex i h]
  refine ⟨p,G.vertex_surjective.comp a.vertexEquiv.surjective,
    fun i => a.flip (I i) ^^ G.flip i,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro j
    change _ = G.vertexMap (a.vertexEquiv (D.cuspVertex j))
    rw [a.cusp_eq]
    exact G.cusp_eq j
  · intro i j
    rw [G.edge_eq]
    change _ = G.vertexMap (a.vertexEquiv (D.edgeVertex _))
    rw [a.edge_eq]
    cases hA : a.flip (I i) <;> cases hG : G.flip i <;> simp_all
  · intro i hi
    rw [hSide i hi 0,hSide i hi 1]
    exact G.deleted_same_vertex i hi
  · intro v w h
    have hp := G.fiber_connected (a.vertexEquiv v) (a.vertexEquiv w) h
    have hLift {x y : Fin D'.components} (hv : Relation.ReflTransGen (D'.DeletedAdjacent I) x y) :
        Relation.ReflTransGen (D.DeletedAdjacent I) (a.vertexEquiv.symm x) (a.vertexEquiv.symm y) := by
      induction hv with
      | refl => exact .refl
      | tail _ hStep ih => exact .tail ih (deleted_adjacent_relabel a.symm hStep)
    simpa only [Equiv.symm_apply_apply] using hLift hp
  · intro c
    let R := Finset.univ.filter (fun v => p v = c)
    let R' := Finset.univ.filter (fun v => G.vertexMap v = c)
    have hR : R.map a.vertexEquiv.toEmbedding = R' := by
      ext v
      obtain ⟨w,rfl⟩ := a.vertexEquiv.surjective v
      simp [R,R',p]
    have hCard : R.card = R'.card := by rw [←hR,Finset.card_map]
    have hSum : (∑ v ∈ R, D.genus v) = ∑ v ∈ R', D'.genus v := by
      rw [← hR,Finset.sum_map]
      exact Finset.sum_congr rfl (fun v _ => (a.genus_eq v).symm)
    have hEdges : Finset.univ.filter (fun i => i ∉ range I ∧ p (D.edgeVertex (i,0)) = c) =
        Finset.univ.filter (fun i => i ∉ range I ∧ G.vertexMap (D'.edgeVertex (i,0)) = c) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact and_congr_right (fun hi => by rw [hSide i hi 0])
    rw [hCard,hSum,hEdges]
    exact G.genus_euler c

end WP.External.MulticurveCutData
