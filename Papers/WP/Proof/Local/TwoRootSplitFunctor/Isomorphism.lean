import Papers.WP.Proof.Local.TwoRootSplitFunctor.Colours

/-! A full descriptor isomorphism lifts to the genuine ordered TWO-root
split when the ordinary germ/cusp colours commute with that isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSplitFunctor
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootSplit
variable {n r : ℕ} {E F : MulticurveCutData n r}
  (I : E.Isomorphism F) (w : Fin E.components) (v : Fin F.components)
  (hroot : I.vertexEquiv w=v) (h0 h1 : ℕ)
  (sE : CarrierSide E w→Fin 2) (sF : CarrierSide F v→Fin 2)
  (cE : {i : Fin n // E.cuspVertex i=w}→Fin 2)
  (cF : {i : Fin n // F.cuspVertex i=v}→Fin 2)
  (hs : ∀q,sF (rootSideEquiv I hroot q)=sE q)
  (hc : ∀i,cF (rootCuspEquiv I hroot i)=cE i)

include hroot in
/-- Both root genera are independent of the old contracted root genus. -/
theorem split_genus_transport (a : Fin (E.components+1)) :
    (splitRoot F v h0 h1 sF cF).genus (liftVertexEquiv I.vertexEquiv a)=
      (splitRoot E w h0 h1 sE cE).genus a:=by
  refine Fin.lastCases ?_ (fun b=>?_) a
  · simp
  · by_cases hb : b=w
    · subst b
      simp [hroot]
    · have hbf : I.vertexEquiv b≠v:=by
        rw [←hroot]
        exact fun h=>hb (I.vertexEquiv.injective h)
      simp [splitRoot,hb,hbf,I.genus_eq b]

include hroot hc in
/-- Every original cusp label is restored to the correct coloured root. -/
theorem split_cusp_transport (i : Fin n) :
    liftVertexEquiv I.vertexEquiv ((splitRoot E w h0 h1 sE cE).cuspVertex i)=
      (splitRoot F v h0 h1 sF cF).cuspVertex i:=by
  by_cases hi : E.cuspVertex i=w
  · have hif : F.cuspVertex i=v:=(I.cusp_eq i).symm.trans ((congrArg I.vertexEquiv hi).trans hroot)
    have hcol : cF ⟨i,hif⟩=cE ⟨i,hi⟩:=hc ⟨i,hi⟩
    by_cases hz : cE ⟨i,hi⟩=0
    · simp [splitRoot,hi,hif,hcol,hz,hroot]
    · simp [splitRoot,hi,hif,hcol,hz]
  · have hif : F.cuspVertex i≠v:=by
      rw [←I.cusp_eq i,←hroot]
      exact fun h=>hi (I.vertexEquiv.injective h)
    simp [splitRoot,hi,hif,I.cusp_eq i]

include hroot hs in
/-- The SAME physical edge and its original orientation map are retained. -/
theorem split_edge_transport (q : Fin r×Fin 2) :
    liftVertexEquiv I.vertexEquiv ((splitRoot E w h0 h1 sE cE).edgeVertex q)=
      (splitRoot F v h0 h1 sF cF).edgeVertex (I.halfEdgeEquiv q):=by
  by_cases hq : E.edgeVertex q=w
  · have hqf : F.edgeVertex (I.halfEdgeEquiv q)=v:=by
      rw [I.halfEdgeEquiv_incidence,hq,hroot]
    have hcol : sF ⟨I.halfEdgeEquiv q,hqf⟩=sE ⟨q,hq⟩:=hs ⟨q,hq⟩
    by_cases hz : sE ⟨q,hq⟩=0
    · simp [splitRoot,hq,hqf,hcol,hz,hroot]
    · simp [splitRoot,hq,hqf,hcol,hz]
  · have hqf : F.edgeVertex (I.halfEdgeEquiv q)≠v:=by
      rw [I.halfEdgeEquiv_incidence,←hroot]
      exact fun h=>hq (I.vertexEquiv.injective h)
    rw [splitRoot_edge_other E w h0 h1 sE cE q hq,
      splitRoot_edge_other F v h0 h1 sF cF (I.halfEdgeEquiv q) hqf,
      liftVertexEquiv_castSucc]
    exact congrArg Fin.castSucc (I.halfEdgeEquiv_incidence q).symm

/-- A genuine complete TWO-root isomorphism, including every outside vertex,
every cusp label and every oriented germ. Its hypotheses are exactly the two
finite colour-commuting squares, to be discharged by actual nominal labelling. -/
def splitIsomorphism :
    (splitRoot E w h0 h1 sE cE).Isomorphism (splitRoot F v h0 h1 sF cF) where
  vertexEquiv:=liftVertexEquiv I.vertexEquiv
  flip:=I.flip
  genus_eq:=split_genus_transport I w v hroot h0 h1 sE sF cE cF
  cusp_eq:=split_cusp_transport I w v hroot h0 h1 sE sF cE cF hc
  edge_eq e j:=split_edge_transport I w v hroot h0 h1 sE sF cE cF hs (e,j)

@[simp] theorem splitIsomorphism_first_root :
    (splitIsomorphism I w v hroot h0 h1 sE sF cE cF hs hc).vertexEquiv (Fin.castSucc w)=Fin.castSucc v:=by
  change liftVertexEquiv I.vertexEquiv (Fin.castSucc w)=Fin.castSucc v
  exact (liftVertexEquiv_castSucc I.vertexEquiv w).trans (congrArg Fin.castSucc hroot)

@[simp] theorem splitIsomorphism_second_root :
    (splitIsomorphism I w v hroot h0 h1 sE sF cE cF hs hc).vertexEquiv (Fin.last E.components)=Fin.last F.components:=by
  exact liftVertexEquiv_last I.vertexEquiv

end WP.V5.Stage1.TwoRootSplitFunctor
