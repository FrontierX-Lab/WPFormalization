import Papers.WP.Proof.Local.GenuineCutModuli.DescriptorPantsRefinement
import Papers.WP.Proof.Local.GenuineCutModuli.FineCutCuffReindex

/-! The adapted diagram places each labelled cusp, retained signed end,
and internal signed side at its exact original child vertex. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace WP.External.MulticurveCutData

variable {n r p : ℕ} (D : MulticurveCutData n r) {k : Fin D.components → ℕ}
  (T : ∀ c, MulticurveCutData (D.boundaryCount c) (k c))

local notation "C" => D.refineByChildren T
local notation "V" => D.childVertexIndex T
local notation "n₀" => r + Fintype.card (D.ChildEdges (k := k))
local notation "boundaryIndex" c:max => Fintype.equivFin (D.Boundary c)

def refinedRankComponentEquiv (h : n₀ = p) : Fin (h ▸ C).components ≃ Fin (C).components := by
  subst p
  exact Equiv.refl _

/-- Read the full child vertex in the original labelled pants diagram. -/
def adaptedChildVertexEquiv (F : MulticurveCutData n p) (h : n₀ = p) (e : Fin p ≃ Fin p)
    (I : F.Isomorphism ((h ▸ C).reindexFineCuffs e)) : Fin F.components ≃ D.ChildVertices T :=
  I.vertexEquiv.trans ((D.refinedRankComponentEquiv T h).trans (V).symm)

/-- The reindexed physical slots name the retained cuffs and each
original child's internal cuffs in their own prescribed order. -/
theorem adapted_child_slot_indices (h : n₀ = p) (e : Fin p ≃ Fin p)
    (slot : Fin p ≃ Fin r ⊕ D.ChildEdges (k := k))
    (hSlot : slot = e.trans ((finCongr h).symm.trans (D.refinedEdgeIndex (k := k)))) :
    (∀ i : Fin r, slot.symm (Sum.inl i) = e.symm (finCongr h (D.refineKeepEdges i))) ∧
    ∀ (c : Fin D.components) (i : Fin (k c)),
      e (slot.symm (Sum.inr ⟨c,i⟩)) = finCongr h (D.refineInsideEdge ⟨c,i⟩) := by
  constructor
  · intro i
    apply slot.injective
    rw [slot.apply_symm_apply,hSlot]
    change Sum.inl i = (D.refinedEdgeIndex (k := k)) ((finCongr h).symm
      (e (e.symm (finCongr h (D.refineKeepEdges i)))))
    rw [e.apply_symm_apply,Equiv.symm_apply_apply,D.refinedEdgeIndex_keep]
  · intro c i
    have hEffect := congrArg (fun f : Fin p ≃ Fin r ⊕ D.ChildEdges (k := k) => f (slot.symm (Sum.inr ⟨c,i⟩))) hSlot
    change slot (slot.symm (Sum.inr ⟨c,i⟩)) = (D.refinedEdgeIndex (k := k))
      ((finCongr h).symm (e (slot.symm (Sum.inr ⟨c,i⟩)))) at hEffect
    rw [slot.apply_symm_apply] at hEffect
    apply (finCongr h).symm.injective
    apply (D.refinedEdgeIndex (k := k)).injective
    rw [Equiv.symm_apply_apply,D.refinedEdgeIndex_inside]
    exact hEffect.symm

/-- The literal reindexed native refinement has the precise original
child end labels, including the individual retained half-side at a loop. -/
theorem adaptedChildVertexEquiv_original_labels (F : MulticurveCutData n p)
    (h : n₀ = p) (e : Fin p ≃ Fin p) (I : F.Isomorphism ((h ▸ C).reindexFineCuffs e))
    (ι : Fin r → Fin p) (inside : (c : Fin D.components) → Fin (k c) → Fin p)
    (hKeep : ∀ j, e (ι j) = finCongr h (D.refineKeepEdges j))
    (hInside : ∀ c i, e (inside c i) = finCongr h (D.refineInsideEdge ⟨c,i⟩)) :
    let N := D.adaptedChildVertexEquiv T F h e I
    (∀ j : Fin n, N (F.cuspVertex j) = ⟨D.cuspVertex j,
      (T (D.cuspVertex j)).cuspVertex ((boundaryIndex (D.cuspVertex j)) (Sum.inl ⟨j,rfl⟩))⟩) ∧
    (∀ (i : Fin r) (s : Fin 2),
      let b := if I.flip (ι i) then s.rev else s
      let c := D.edgeVertex (i,b)
      N (F.edgeVertex (ι i,s)) = ⟨c,(T c).cuspVertex ((boundaryIndex c) (Sum.inr ⟨(i,b),rfl⟩))⟩) ∧
    ∀ (c : Fin D.components) (i : Fin (k c)) (j : Fin 2),
      N (F.edgeVertex (inside c i,j)) = ⟨c,(T c).edgeVertex (i,if I.flip (inside c i) then j.rev else j)⟩ := by
  subst p
  change (∀ j : Fin n, (V).symm (I.vertexEquiv (F.cuspVertex j)) = _) ∧ _
  refine ⟨fun j => ?_,fun i s => ?_,fun c i j => ?_⟩
  · rw [I.cusp_eq]
    exact D.refineByChildren_cusp_child_vertex T j
  · let b := if I.flip (ι i) then s.rev else s
    change (V).symm (I.vertexEquiv (F.edgeVertex (ι i,s))) = _
    rw [I.edge_eq]
    change (V).symm ((C).edgeVertex (e (ι i),b)) = _
    rw [hKeep]
    exact D.refineByChildren_kept_child_vertex T i b
  · let s := if I.flip (inside c i) then j.rev else j
    change (V).symm (I.vertexEquiv (F.edgeVertex (inside c i,j))) = _
    rw [I.edge_eq]
    change (V).symm ((C).edgeVertex (e (inside c i),s)) = _
    rw [hInside]
    change (V).symm ((C).edgeVertex (D.refineInsideEdge ⟨c,i⟩,s)) = ⟨c,(T c).edgeVertex (i,s)⟩
    rw [D.refineByChildren_inside_edge,Equiv.symm_apply_apply]

end WP.External.MulticurveCutData
