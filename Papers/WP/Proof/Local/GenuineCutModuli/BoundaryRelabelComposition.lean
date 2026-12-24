import Papers.WP.Proof.Local.GenuineCutModuli.Relabelling
import Papers.WP.Proof.Local.CutMatchingMultiplicity.Torsor

/-! Changing the complete cut labelling transports both labels of any
physical cuff and the original cusp labels by the same descriptor map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.CutMatching

variable {n r : ℕ} {E D F : MulticurveCutData n r}

private theorem boundaryEquiv_trans_apply
    (a : E.Isomorphism D) (b : D.Isomorphism F) (c : Fin E.components) (j : E.Boundary c) :
    (a.trans b).boundaryEquiv c j = b.boundaryEquiv (a.vertexEquiv c) (a.boundaryEquiv c j) := by
  cases j with
  | inl p => rfl
  | inr p =>
    rcases p with ⟨⟨e, t⟩, hp⟩
    change Sum.inr (_ : {p : Fin r × Fin 2 // F.edgeVertex p = b.vertexEquiv (a.vertexEquiv c)}) =
      Sum.inr (_ : {p : Fin r × Fin 2 // F.edgeVertex p = b.vertexEquiv (a.vertexEquiv c)})
    apply congrArg Sum.inr
    apply Subtype.ext
    change (e, if a.flip e ^^ b.flip e then t.rev else t) =
      (e, if b.flip e then (if a.flip e then t.rev else t).rev else (if a.flip e then t.rev else t))
    cases a.flip e <;> cases b.flip e <;> simp

private theorem boundaryIndexEquiv_trans_apply
    (a : E.Isomorphism D) (b : D.Isomorphism F) (c : Fin E.components)
    (j : Fin (E.boundaryCount c)) :
    (a.trans b).boundaryIndexEquiv c j =
      b.boundaryIndexEquiv (a.vertexEquiv c) (a.boundaryIndexEquiv c j) := by
  let j₀ := (@Fintype.equivFin (E.Boundary c) (MulticurveCutData.instFintypeBoundary E c)).symm j
  let eD := @Fintype.equivFin (D.Boundary (a.vertexEquiv c))
    (MulticurveCutData.instFintypeBoundary D (a.vertexEquiv c))
  let eF := @Fintype.equivFin (F.Boundary (b.vertexEquiv (a.vertexEquiv c)))
    (MulticurveCutData.instFintypeBoundary F (b.vertexEquiv (a.vertexEquiv c)))
  change eF ((a.trans b).boundaryEquiv c j₀) =
    eF (b.boundaryEquiv (a.vertexEquiv c) (eD.symm (eD (a.boundaryEquiv c j₀))))
  rw [eD.symm_apply_apply, boundaryEquiv_trans_apply]

private theorem boundaryIndexRelabel_eq
    (a : D.Isomorphism D) (c : Fin D.components) (j : Fin (D.boundaryCount c)) :
    boundaryIndexRelabel D a c j = a.boundaryIndexEquiv c j := by
  let k := (@Fintype.equivFin (D.Boundary c) (MulticurveCutData.instFintypeBoundary D c)).symm j
  change Fintype.equivFin _ (boundaryRelabel D a c k) = Fintype.equivFin _ (a.boundaryEquiv c k)
  congr 1
  cases k <;> rfl

private theorem trans_symm_trans (a b : E.Isomorphism D) : a.trans (a.symm.trans b) = b := by
  apply isomorphism_ext
  · apply Equiv.ext
    intro v
    simp [MulticurveCutData.Isomorphism.trans, MulticurveCutData.Isomorphism.symm]
  · funext e
    change (a.flip e ^^ (a.flip e ^^ b.flip e)) = b.flip e
    cases a.flip e <;> cases b.flip e <;> rfl

/-- A boundary index read in either complete presentation describes the
same cusp or signed half-side after the induced descriptor relabelling. -/
theorem boundaryIndexRelabel_between_presentations
    (a b : E.Isomorphism D) (c : Fin E.components) (j : Fin (E.boundaryCount c)) :
    let k := a.symm.trans b
    let h : k.vertexEquiv (a.vertexEquiv c) = b.vertexEquiv c :=
      congrArg (fun f : E.Isomorphism D => f.vertexEquiv c) (trans_symm_trans a b)
    Fin.cast (congrArg D.boundaryCount h)
      (boundaryIndexRelabel D k (a.vertexEquiv c) (a.boundaryIndexEquiv c j)) = b.boundaryIndexEquiv c j := by
  let k := a.symm.trans b
  change Fin.cast (congrArg D.boundaryCount
    (congrArg (fun f : E.Isomorphism D => f.vertexEquiv c) (trans_symm_trans a b)))
      (boundaryIndexRelabel D k (a.vertexEquiv c) (a.boundaryIndexEquiv c j)) = _
  rw [boundaryIndexRelabel_eq, ← boundaryIndexEquiv_trans_apply]
  have hTransport (d : E.Isomorphism D) (hd : d = b) :
      Fin.cast (congrArg D.boundaryCount
        (congrArg (fun f : E.Isomorphism D => f.vertexEquiv c) hd)) (d.boundaryIndexEquiv c j) =
      b.boundaryIndexEquiv c j := by subst d; rfl
  exact hTransport _ (trans_symm_trans a b)

end WP.V5.GenuineChildCut
