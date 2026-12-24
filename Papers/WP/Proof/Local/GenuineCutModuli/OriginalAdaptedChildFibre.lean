import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedChildVertexLabels
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildPantsIncidenceAssembly

/-! Read each original child vertex from the actual native coarse fibre,
using the very same labelled end indices as the chamber marking. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.GenuineChildCut

open WP.External

variable {n k p : ℕ} (Q D : MulticurveCutData n k) (F : MulticurveCutData n p)
  {r : Fin D.components → ℕ} (T : ∀ c, MulticurveCutData (D.boundaryCount c) (r c))
  (A : Q.Isomorphism D) (ι : Fin k ↪ Fin p) (B : F.Gluing ι Q)

local notation "C" => D.refineByChildren T
local notation "m" => k + Fintype.card (D.ChildEdges (k := r))
local notation "idx" c:max => (A.boundaryEquiv c).trans (Fintype.equivFin (D.Boundary (A.vertexEquiv c)))

private theorem pairedChildCusp_eq (i : Fin n) (c : Fin D.components) (hc : D.cuspVertex i = c) :
    (⟨c,(T c).cuspVertex (Fintype.equivFin (D.Boundary c) (Sum.inl ⟨i,hc⟩))⟩ : D.ChildVertices T) =
      ⟨D.cuspVertex i,(T (D.cuspVertex i)).cuspVertex
        (Fintype.equivFin (D.Boundary (D.cuspVertex i)) (Sum.inl ⟨i,rfl⟩))⟩ := by
  subst c
  rfl

private theorem pairedChildWall_eq (i : Fin k × Fin 2) (c : Fin D.components) (hc : D.edgeVertex i = c) :
    (⟨c,(T c).cuspVertex (Fintype.equivFin (D.Boundary c) (Sum.inr ⟨i,hc⟩))⟩ : D.ChildVertices T) =
      ⟨D.edgeVertex i,(T (D.edgeVertex i)).cuspVertex
        (Fintype.equivFin (D.Boundary (D.edgeVertex i)) (Sum.inr ⟨i,rfl⟩))⟩ := by
  subst c
  rfl

/-- The assigned coarse fibre reads the exact fixed stock child vertices,
with separate labels for the two ends of a retained loop. -/
theorem exists_original_adapted_child_fibre_equiv
    (h : m = p) (e : Fin p ≃ Fin p) (I : F.Isomorphism ((h ▸ C).reindexFineCuffs e))
    (inside : (c : Fin D.components) → Fin (r c) → Fin p)
    (hKeep : ∀ j, e (ι j) = finCongr h (D.refineKeepEdges j))
    (hInside : ∀ c i, e (inside c i) = finCongr h (D.refineInsideEdge ⟨c,i⟩))
    (hParent : ∀ v, A.vertexEquiv (B.vertexMap v) = (D.adaptedChildVertexEquiv T F h e I v).1)
    (hFlip : ∀ i, A.flip i = I.flip (ι i))
    (c : Fin Q.components) :
    let Y := {v : Fin F.components // B.vertexMap v = c}
    let t := A.vertexEquiv c
    ∃ target : Y ≃ Fin (T t).components,
      (∀ (j : Q.Boundary c) (v : Y), v.val = original_retained_end_fine_vertex Q c F ι j →
        target v = (T t).cuspVertex ((idx c) j)) ∧
      ∀ (i : Fin (r t)) (s : Fin 2) (v : Y), v.val = F.edgeVertex (inside t i,s) →
        target v = (T t).edgeVertex (i,if I.flip (inside t i) then s.rev else s) := by
  intro Y t
  let N := D.adaptedChildVertexEquiv T F h e I
  obtain ⟨q,hq⟩ := D.exists_refined_child_vertex_equiv T (A.vertexEquiv ∘ B.vertexMap) N hParent t
  let b : Y ≃ {v : Fin F.components // A.vertexEquiv (B.vertexMap v) = t} :=
    (Equiv.refl _).subtypeEquiv (fun v => A.vertexEquiv.injective.eq_iff.symm)
  let target := b.trans q
  have hEffect (v : Y) : (⟨t,target v⟩ : D.ChildVertices T) = N v.val := hq (b v)
  have hLabel := D.adaptedChildVertexEquiv_original_labels T F h e I ι inside hKeep hInside
  refine ⟨target,?_,?_⟩
  · intro j v hv
    refine eq_of_heq (Sigma.mk.inj ((hEffect v).trans ?_)).2
    rcases j with j | j
    · change v.val = F.cuspVertex j.val at hv
      rw [hv]
      obtain ⟨i,hi⟩ := j
      change N (F.cuspVertex i) = ⟨t,(T t).cuspVertex
        (Fintype.equivFin (D.Boundary t) (Sum.inl ⟨i,(A.cusp_eq i).symm.trans (congrArg A.vertexEquiv hi)⟩))⟩
      exact (hLabel.1 i).trans (pairedChildCusp_eq D T i t _).symm
    · obtain ⟨⟨i,s⟩,hi⟩ := j
      change v.val = F.edgeVertex (ι i,s) at hv
      rw [hv]
      let j' := if A.flip i then s.rev else s
      have hj' : D.edgeVertex (i,j') = t := (A.edge_eq i s).symm.trans (congrArg A.vertexEquiv hi)
      change N (F.edgeVertex (ι i,s)) = ⟨t,(T t).cuspVertex
        (Fintype.equivFin (D.Boundary t) (Sum.inr ⟨(i,j'),hj'⟩))⟩
      have hs := hLabel.2.1 i s
      rw [←hFlip] at hs
      exact hs.trans (pairedChildWall_eq D T (i,j') t hj').symm
  · intro i s v hv
    exact eq_of_heq (Sigma.mk.inj ((hEffect v).trans ((congrArg N hv).trans (hLabel.2.2 t i s)))).2

end WP.V5.GenuineChildCut
