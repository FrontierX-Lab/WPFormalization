import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! The forward and inverse reads of the same original named cusp or
signed half-wall give the same child boundary index. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace WP.External.MulticurveCutData.Isomorphism

variable {n k : ℕ} {Q D : MulticurveCutData n k}

private def moveBoundary {c d : Fin D.components} (h : c = d) (b : D.Boundary c) : D.Boundary d :=
  h ▸ b

private theorem read_moveBoundary {c d : Fin D.components} (h : c = d) (b : D.Boundary c) :
    Fintype.equivFin (D.Boundary d) (moveBoundary h b) =
      finCongr (congrArg D.boundaryCount h) (Fintype.equivFin (D.Boundary c) b) := by
  subst d
  rfl

private theorem moveBoundary_cusp {c d : Fin D.components} (h : c = d)
    (j : Fin n) (hj : D.cuspVertex j = c) :
    moveBoundary h (Sum.inl ⟨j,hj⟩) = Sum.inl ⟨j,hj.trans h⟩ := by
  subst d
  rfl

private theorem moveBoundary_wall {c d : Fin D.components} (h : c = d)
    (s : Fin k × Fin 2) (hs : D.edgeVertex s = c) :
    moveBoundary h (Sum.inr ⟨s,hs⟩) = Sum.inr ⟨s,hs.trans h⟩ := by
  subst d
  rfl

/-- The native-to-original index and the inverse original-to-native
index coincide at the same actual child, including retained signed loops. -/
theorem boundaryIndexEquiv_inverse_read (A : Q.Isomorphism D) (c : Fin D.components) :
    let u := A.vertexEquiv.symm c
    ∀ j, (A.symm.boundaryIndexEquiv c).symm j =
      finCongr (congrArg D.boundaryCount (A.vertexEquiv.apply_symm_apply c)) (A.boundaryIndexEquiv u j) := by
  intro u j
  let q : Q.Boundary u ≃ Fin (Q.boundaryCount u) := Fintype.equivFin (Q.Boundary u)
  let d : D.Boundary c ≃ Fin (D.boundaryCount c) := Fintype.equivFin (D.Boundary c)
  let h := A.vertexEquiv.apply_symm_apply c
  obtain ⟨b,rfl⟩ := q.surjective j
  let e := Fintype.equivFin (D.Boundary (A.vertexEquiv u))
  let b' := moveBoundary h (A.boundaryEquiv u b)
  have hNative : A.boundaryIndexEquiv u (q b) = e (A.boundaryEquiv u b) :=
    congrArg (fun v => e (A.boundaryEquiv u v)) (q.symm_apply_apply b)
  have hReverse : A.symm.boundaryIndexEquiv c (d b') = q (A.symm.boundaryEquiv c b') :=
    congrArg (fun v => q (A.symm.boundaryEquiv c v)) (d.symm_apply_apply b')
  have hMove : d b' = finCongr (congrArg D.boundaryCount h) (A.boundaryIndexEquiv u (q b)) :=
    (read_moveBoundary h (A.boundaryEquiv u b)).trans
      (congrArg (finCongr (congrArg D.boundaryCount h)) hNative.symm)
  have hFixed : b = A.symm.boundaryEquiv c b' := by
    rcases b with ⟨j,hj⟩ | ⟨⟨i,s⟩,hs⟩
    · change Sum.inl ⟨j,hj⟩ = A.symm.boundaryEquiv c
        (moveBoundary h (Sum.inl ⟨j,(A.cusp_eq j).symm.trans (congrArg A.vertexEquiv hj)⟩))
      rw [moveBoundary_cusp]
      rfl
    · let v := if A.flip i then s.rev else s
      change Sum.inr ⟨(i,s),hs⟩ = A.symm.boundaryEquiv c
        (moveBoundary h (Sum.inr ⟨(i,v),(A.edge_eq i s).symm.trans (congrArg A.vertexEquiv hs)⟩))
      rw [moveBoundary_wall]
      apply congrArg Sum.inr
      apply Subtype.ext
      change (i,s) = (i,if A.flip i then v.rev else v)
      cases hf : A.flip i <;> simp [v,hf]
  exact (A.symm.boundaryIndexEquiv c).symm_apply_eq.mpr
    (((congrArg q hFixed).trans hReverse.symm).trans (congrArg (A.symm.boundaryIndexEquiv c) hMove))

end WP.External.MulticurveCutData.Isomorphism
