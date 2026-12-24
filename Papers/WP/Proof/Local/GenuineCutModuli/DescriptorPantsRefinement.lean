import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Replace the original vertices by their labelled child cut diagrams.
All external cusp and half-cuff labels attach to the original child end. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000

open Set Function
open scoped BigOperators

namespace WP.External.MulticurveCutData

variable {n r : ℕ} (D : MulticurveCutData n r)

abbrev CutEnd := Fin n ⊕ (Fin r × Fin 2)

def cutEndVertex : CutEnd (n := n) (r := r) → Fin D.components :=
  Sum.elim D.cuspVertex D.edgeVertex

/-- The boundary of one vertex is the fibre of the original end
incidence map over that vertex. -/
def boundaryCutEndFiber (c : Fin D.components) : D.Boundary c ≃ {e // D.cutEndVertex e = c} where
  toFun
    | .inl i => ⟨.inl i.val,i.property⟩
    | .inr i => ⟨.inr i.val,i.property⟩
  invFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr i,h⟩ => .inr ⟨i,h⟩
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _,_⟩ <;> rfl

private def childCuspOfEnd :
    CutEnd (n := n) (r := r) ≃ Σ c : Fin D.components, Fin (D.boundaryCount c) :=
  (Equiv.sigmaFiberEquiv D.cutEndVertex).symm.trans
    (Equiv.sigmaCongrRight (fun c => (D.boundaryCutEndFiber c).symm.trans (Fintype.equivFin (D.Boundary c))))

variable {k : Fin D.components → ℕ} (T : ∀ c, MulticurveCutData (D.boundaryCount c) (k c))

abbrev ChildVertices := Σ c : Fin D.components, Fin (T c).components
abbrev ChildEdges := Σ c : Fin D.components, Fin (k c)

def childVertexIndex : D.ChildVertices T ≃ Fin (Fintype.card (D.ChildVertices T)) :=
  Fintype.equivFin _

/-- The original outer edge slots come first. The other slots retain both
the originating component and the internal edge of its own diagram. -/
def refinedEdgeIndex : Fin (r + Fintype.card (D.ChildEdges (k := k))) ≃
    Fin r ⊕ D.ChildEdges (k := k) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm)

def refineKeepEdges : Fin r ↪ Fin (r + Fintype.card (D.ChildEdges (k := k))) :=
  ⟨Fin.castAdd _,fun _ _ h => Fin.castAdd_inj.mp h⟩

def refineInsideEdge (e : D.ChildEdges (k := k)) : Fin (r + Fintype.card (D.ChildEdges (k := k))) :=
  Fin.natAdd r (Fintype.equivFin _ e)

@[simp] theorem refinedEdgeIndex_keep (i : Fin r) :
    D.refinedEdgeIndex (k := k) (D.refineKeepEdges i) = Sum.inl i := by
  change (Equiv.sumCongr (Equiv.refl (Fin r)) (Fintype.equivFin (D.ChildEdges (k := k))).symm)
    (finSumFinEquiv.symm (Fin.castAdd _ i)) = _
  rw [show Fin.castAdd (Fintype.card (D.ChildEdges (k := k))) i = finSumFinEquiv (Sum.inl i) from rfl,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem refinedEdgeIndex_inside (e : D.ChildEdges (k := k)) :
    D.refinedEdgeIndex (D.refineInsideEdge e) = Sum.inr e := by
  change (Equiv.sumCongr (Equiv.refl (Fin r)) (Fintype.equivFin (D.ChildEdges (k := k))).symm)
    (finSumFinEquiv.symm (Fin.natAdd r (Fintype.equivFin (D.ChildEdges (k := k)) e))) = _
  rw [show Fin.natAdd r (Fintype.equivFin (D.ChildEdges (k := k)) e) =
    finSumFinEquiv (Sum.inr (Fintype.equivFin (D.ChildEdges (k := k)) e)) from rfl,Equiv.symm_apply_apply]
  simp

private def internalHalfEndsEquiv :
    D.ChildEdges (k := k) × Fin 2 ≃ Σ c : Fin D.components, Fin (k c) × Fin 2 where
  toFun x := ⟨x.1.1,x.1.2,x.2⟩
  invFun x := (⟨x.1,x.2.1⟩,x.2.2)
  left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
  right_inv := by rintro ⟨_,_,_⟩; rfl

private def refinedEndsEquiv :
    CutEnd (n := n) (r := r + Fintype.card (D.ChildEdges (k := k))) ≃
      Σ c : Fin D.components, CutEnd (n := D.boundaryCount c) (r := k c) :=
  let Q := ((D.refinedEdgeIndex (k := k)).prodCongr (Equiv.refl (Fin 2))).trans
    (Equiv.sumProdDistrib (Fin r) (D.ChildEdges (k := k)) (Fin 2))
  (Equiv.sumCongr (Equiv.refl (Fin n)) Q).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((D.childCuspOfEnd.sumCongr (D.internalHalfEndsEquiv (k := k))).trans
        (Equiv.sigmaSumDistrib _ _).symm))

private def refinedEndOwner (x : Σ c : Fin D.components,
    CutEnd (n := D.boundaryCount c) (r := k c)) : D.ChildVertices T :=
  ⟨x.1,(T x.1).cutEndVertex x.2⟩

/-- The genuine labelled diagram obtained by retaining the original
edges and splitting each vertex by its own child cut diagram. -/
def refineByChildren : MulticurveCutData n (r + Fintype.card (D.ChildEdges (k := k))) where
  components := Fintype.card (D.ChildVertices T)
  genus v := let u := (D.childVertexIndex T).symm v; (T u.1).genus u.2
  cuspVertex i := D.childVertexIndex T (D.refinedEndOwner T (D.refinedEndsEquiv (.inl i)))
  edgeVertex e := D.childVertexIndex T (D.refinedEndOwner T (D.refinedEndsEquiv (.inr e)))

local notation "C" => D.refineByChildren T
local notation "V" => D.childVertexIndex T

/-- The parent label of an original cusp is the original parent at
which it was attached. -/
theorem refineByChildren_cusp_parent (i : Fin n) :
    ((V).symm ((C).cuspVertex i)).1 = D.cuspVertex i := by
  change ((V).symm ((V) (D.refinedEndOwner T (D.refinedEndsEquiv (.inl i))))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The original parent edge is attached at exactly its original two
parent vertices, including both incidences of a loop. -/
theorem refineByChildren_kept_parent (e : Fin r) (s : Fin 2) :
    ((V).symm ((C).edgeVertex (D.refineKeepEdges e,s))).1 = D.edgeVertex (e,s) := by
  change ((V).symm ((V) (D.refinedEndOwner T (D.refinedEndsEquiv (.inr (D.refineKeepEdges e,s)))))).1 = _
  rw [Equiv.symm_apply_apply]
  simp only [refinedEndsEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr, Equiv.prodCongr_apply,Prod.map_apply',Equiv.refl_apply,D.refinedEdgeIndex_keep]
  rfl

/-- An internal child edge reads exactly its original local half-side. -/
theorem refineByChildren_inside_edge (c : Fin D.components) (e : Fin (k c)) (s : Fin 2) :
    (C).edgeVertex (D.refineInsideEdge ⟨c,e⟩,s) = (V) ⟨c,(T c).edgeVertex (e,s)⟩ := by
  change (V) (D.refinedEndOwner T (D.refinedEndsEquiv (.inr (D.refineInsideEdge ⟨c,e⟩,s)))) = _
  simp only [refinedEndsEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr, Equiv.prodCongr_apply,Prod.map_apply',Equiv.refl_apply,D.refinedEdgeIndex_inside]
  rfl

private def childEndFiber (c : Fin D.components) (v : Fin (T c).components) :
    {x // D.refinedEndOwner T x = ⟨c,v⟩} ≃ {x // (T c).cutEndVertex x = v} where
  toFun := by
    rintro ⟨⟨a,x⟩,h⟩
    have ha := congrArg Sigma.fst h
    change a = c at ha
    subst a
    refine ⟨x,?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  invFun x := ⟨⟨c,x.val⟩,congrArg (Sigma.mk c) x.property⟩
  left_inv := by
    rintro ⟨⟨a,x⟩,h⟩
    have ha := congrArg Sigma.fst h
    change a = c at ha
    subst a
    rfl
  right_inv _ := rfl

/-- The local ends in the refined diagram are exactly the ends of the
chosen original child chart, with each old cusp carrying its new label. -/
def refineByChildren_boundary_equiv (c : Fin D.components) (v : Fin (T c).components) :
    (C).Boundary ((V) ⟨c,v⟩) ≃ (T c).Boundary v :=
  ((C).boundaryCutEndFiber ((V) ⟨c,v⟩)).trans
    (((D.refinedEndsEquiv (k := k)).subtypeEquiv (fun x => by
      cases x <;> exact (V).injective.eq_iff)).trans
      ((D.childEndFiber T c v).trans ((T c).boundaryCutEndFiber v).symm))

theorem refineByChildren_boundary_count (c : Fin D.components) (v : Fin (T c).components) :
    (C).boundaryCount ((V) ⟨c,v⟩) = (T c).boundaryCount v := by
  unfold boundaryCount
  exact @Fintype.card_congr _ _ ((C).instFintypeBoundary ((V) ⟨c,v⟩)) ((T c).instFintypeBoundary v)
    (D.refineByChildren_boundary_equiv T c v)

local notation "i" c:max => Fintype.equivFin (D.Boundary c)

/-- The actual ambient cusp keeps its own individual child cusp label. -/
theorem refineByChildren_cusp_child_vertex (j : Fin n) :
    (V).symm ((C).cuspVertex j) = ⟨D.cuspVertex j,
      (T (D.cuspVertex j)).cuspVertex ((i (D.cuspVertex j)) (Sum.inl ⟨j,rfl⟩))⟩ := by
  change (V).symm ((V) _) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Each retained signed cuff is a separately labelled child cusp. -/
theorem refineByChildren_kept_child_vertex (e : Fin r) (s : Fin 2) :
    (V).symm ((C).edgeVertex (D.refineKeepEdges e,s)) = ⟨D.edgeVertex (e,s),
      (T (D.edgeVertex (e,s))).cuspVertex ((i (D.edgeVertex (e,s))) (Sum.inr ⟨(e,s),rfl⟩))⟩ := by
  change (V).symm ((V) _) = _
  rw [Equiv.symm_apply_apply]
  simp only [refinedEndsEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Prod.map_apply',Equiv.refl_apply,D.refinedEdgeIndex_keep]
  rfl

/-- A declared parent label identifies its whole fibre with the single
original child vertex type, preserving each actual fine vertex. -/
theorem exists_refined_child_vertex_equiv {m : ℕ} (p : Fin m → Fin D.components)
    (e : Fin m ≃ D.ChildVertices T) (hp : ∀ v, p v = (e v).1) (c : Fin D.components) :
    ∃ q : {v // p v = c} ≃ Fin (T c).components, ∀ v, (⟨c,q v⟩ : D.ChildVertices T) = e v.val := by
  let b : {v : Fin m // p v = c} ≃ {x : D.ChildVertices T // x.1 = c} :=
    e.subtypeEquiv (fun v => by rw [hp])
  let j : {x : D.ChildVertices T // x.1 = c} ≃ Fin (T c).components :=
    { toFun := fun x => x.property ▸ x.val.2
      invFun := fun x => ⟨⟨c,x⟩,rfl⟩
      left_inv := by rintro ⟨⟨v,x⟩,rfl⟩; rfl
      right_inv := fun x => rfl }
  refine ⟨b.trans j,?_⟩
  intro v
  have h := congrArg Subtype.val (j.symm_apply_apply (b v))
  exact h

end WP.External.MulticurveCutData
