import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! The two fine cuts of one actual coarse chamber have identical
outside vertices, with the two internal shores matched as selected. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Set Function

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D E : MulticurveCutData n r} {K : MulticurveCutData n q}
  {ι : Fin q ↪ Fin r} (G : D.Gluing ι K) (H : E.Gluing ι K)

/-- A one-cuff gluing has only the two original adjacent vertices over
its affected coarse vertex. -/
theorem single_deleted_cuff_fibre
    (e : Fin r) (hOmit : ∀ j, j ∉ range ι ↔ j = e) (x : Fin D.components) :
    G.vertexMap x = G.vertexMap (D.edgeVertex (e,0)) ↔
      x = D.edgeVertex (e,0) ∨ x = D.edgeVertex (e,1) := by
  constructor
  · intro h
    have hP := G.fiber_connected _ _ h.symm
    cases hP with
    | refl => exact Or.inl rfl
    | tail _ step =>
      obtain ⟨i,hi,h | h⟩ := step
      · rw [(hOmit i).mp hi] at h
        exact Or.inr h.2.symm
      · rw [(hOmit i).mp hi] at h
        exact Or.inl h.2.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (G.deleted_same_vertex e ((hOmit e).mpr rfl)).symm

/-- Every coarse vertex other than the component affected by the one
removed cuff has its unique original fine representative. -/
theorem single_deleted_cuff_fibre_injective_outside
    (e : Fin r) (hOmit : ∀ j, j ∉ range ι ↔ j = e) {x y : Fin D.components}
    (hx : G.vertexMap x ≠ G.vertexMap (D.edgeVertex (e,0)))
    (h : G.vertexMap x = G.vertexMap y) : x = y := by
  have hP := G.fiber_connected _ _ h
  clear h
  induction hP with
  | refl => rfl
  | @tail u v _ step ih =>
    obtain ⟨i,hi,h | h⟩ := step
    · rw [(hOmit i).mp hi] at h
      exact (hx (congrArg G.vertexMap (ih.trans h.1.symm))).elim
    · rw [(hOmit i).mp hi] at h
      exact (hx ((congrArg G.vertexMap (ih.trans h.1.symm)).trans
        (G.deleted_same_vertex e ((hOmit e).mpr rfl)).symm)).elim

/-- Match two original one-cuff refinements by the selected pairing of
true internal shores. Outside that pair the coarse blocks match uniquely. -/
theorem original_single_deleted_cuff_vertex_equiv
    (e : Fin r) (hOmit : ∀ j, j ∉ range ι ↔ j = e)
    (hD : D.edgeVertex (e,0) ≠ D.edgeVertex (e,1))
    (hE : E.edgeVertex (e,0) ≠ E.edgeVertex (e,1))
    (hParent : G.vertexMap (D.edgeVertex (e,0)) = H.vertexMap (E.edgeVertex (e,0)))
    (flip : Bool) :
    ∃ A : Fin D.components ≃ Fin E.components,
      (∀ x, H.vertexMap (A x) = G.vertexMap x) ∧
      ∀ j : Fin 2, A (D.edgeVertex (e,j)) = E.edgeVertex (e,if flip then j.rev else j) := by
  classical
  let p := G.vertexMap (D.edgeVertex (e,0))
  let oldL := D.edgeVertex (e,0)
  let oldR := D.edgeVertex (e,1)
  let newL := E.edgeVertex (e,if flip then (0 : Fin 2).rev else 0)
  let newR := E.edgeVertex (e,if flip then (1 : Fin 2).rev else 1)
  have hNew : newL ≠ newR := by
    cases flip
    · exact hE
    · exact hE.symm
  have hLeft : H.vertexMap newL = p := by
    cases flip
    · exact hParent.symm
    · exact (H.deleted_same_vertex e ((hOmit e).mpr rfl)).symm.trans hParent.symm
  have hRight : H.vertexMap newR = p := by
    cases flip
    · exact (H.deleted_same_vertex e ((hOmit e).mpr rfl)).symm.trans hParent.symm
    · exact hParent.symm
  let f (x : Fin D.components) : Fin E.components :=
    if x = oldL then newL else if x = oldR then newR else Classical.choose (H.vertex_surjective (G.vertexMap x))
  have hMapped (x : Fin D.components) : H.vertexMap (f x) = G.vertexMap x := by
    dsimp only [f]
    by_cases hL : x = oldL
    · rw [ite_eq_left hL,hL]; exact hLeft
    by_cases hR : x = oldR
    · rw [ite_eq_right hL,ite_eq_left hR,hR,hRight]
      exact G.deleted_same_vertex e ((hOmit e).mpr rfl)
    · rw [ite_eq_right hL,ite_eq_right hR]
      exact Classical.choose_spec (H.vertex_surjective (G.vertexMap x))
  have hAt : f oldL = newL ∧ f oldR = newR := by
    constructor
    · simp only [f,ite_true]
    · have h : oldR ≠ oldL := Ne.symm hD
      simp only [f,ite_eq_right h,ite_true]
  have hInj : Injective f := by
    intro x y h
    have hXY : G.vertexMap x = G.vertexMap y := (hMapped x).symm.trans ((congrArg H.vertexMap h).trans (hMapped y))
    by_cases hX : G.vertexMap x = p
    · have hx := (single_deleted_cuff_fibre G e hOmit x).mp hX
      have hy := (single_deleted_cuff_fibre G e hOmit y).mp (hXY.symm.trans hX)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact (hNew (hAt.1.symm.trans (h.trans hAt.2))).elim
      · exact (hNew (hAt.1.symm.trans (h.symm.trans hAt.2))).elim
      · rfl
    · exact single_deleted_cuff_fibre_injective_outside G e hOmit hX hXY
  have hSurj : Surjective f := by
    intro y
    by_cases hY : H.vertexMap y = p
    · have hSide := (single_deleted_cuff_fibre H e hOmit y).mp (hY.trans hParent)
      have hSide' : y = newL ∨ y = newR := by
        cases flip
        · exact hSide
        · exact hSide.symm
      rcases hSide' with h | h
      · exact ⟨oldL,hAt.1.trans h.symm⟩
      · exact ⟨oldR,hAt.2.trans h.symm⟩
    · obtain ⟨x,hx⟩ := G.vertex_surjective (H.vertexMap y)
      have h' : H.vertexMap (f x) = H.vertexMap y := (hMapped x).trans hx
      have h'' : H.vertexMap (f x) ≠ H.vertexMap (E.edgeVertex (e,0)) := by
        rw [h',←hParent]
        exact hY
      exact ⟨x,single_deleted_cuff_fibre_injective_outside H e hOmit h'' h'⟩
  refine ⟨Equiv.ofBijective f ⟨hInj,hSurj⟩,hMapped,fun j => ?_⟩
  fin_cases j
  · exact hAt.1
  · exact hAt.2

#print axioms original_single_deleted_cuff_vertex_equiv

end WP.External.MulticurveCutData
