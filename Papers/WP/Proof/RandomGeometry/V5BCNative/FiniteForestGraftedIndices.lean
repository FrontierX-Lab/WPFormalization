import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootChildObservation.Relabel

/-! The actual nodes of a grafted finite shape, with their original
binary-tree addresses before and after insertion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring

private def graftNodeShuffle (C D L R : Type) (F : L ⊕ R → Type) :
    (Unit ⊕ ((C ⊕ (Σ i : L, F (.inl i))) ⊕ (D ⊕ (Σ i : R, F (.inr i))))) ≃
      ((Unit ⊕ (C ⊕ D)) ⊕ (Σ i : L ⊕ R, F i)) where
  toFun
    | .inl u => .inl (.inl u)
    | .inr (.inl (.inl c)) => .inl (.inr (.inl c))
    | .inr (.inl (.inr ⟨i,v⟩)) => .inr ⟨.inl i,v⟩
    | .inr (.inr (.inl d)) => .inl (.inr (.inr d))
    | .inr (.inr (.inr ⟨i,v⟩)) => .inr ⟨.inr i,v⟩
  invFun
    | .inl (.inl u) => .inl u
    | .inl (.inr (.inl c)) => .inr (.inl (.inl c))
    | .inr ⟨.inl i,v⟩ => .inr (.inl (.inr ⟨i,v⟩))
    | .inl (.inr (.inr d)) => .inr (.inr (.inl d))
    | .inr ⟨.inr i,v⟩ => .inr (.inr (.inr ⟨i,v⟩))
  left_inv := by
    rintro (u | ((c | ⟨i,v⟩) | (d | ⟨i,v⟩))) <;> rfl
  right_inv := by
    rintro ((u | (c | d)) | ⟨i,v⟩)
    · rfl
    · rfl
    · rfl
    · cases i <;> rfl

/-- Each real grafted node is a retained original cubic node or a real
node of the branch inserted into a unique original leaf slot. -/
def graftNodeIndexEquiv : (s : Shape) → (t : LeafNodeIndex s → Shape) →
    NodeIndex (graftLeafShapes s t) ≃ (CubicIndex s ⊕ (Σ i : LeafNodeIndex s, NodeIndex (t i)))
  | .nil,t => {
      toFun := fun v => .inr ⟨(),v⟩
      invFun := Sum.elim Empty.elim (fun ⟨(),v⟩ => v)
      left_inv := by intro v; rfl
      right_inv := by
        rintro (h | ⟨i,v⟩)
        · exact Empty.elim h
        · cases i
          rfl }
  | .node () l r,t =>
    (Equiv.sumCongr (Equiv.refl Unit)
      (Equiv.sumCongr (graftNodeIndexEquiv l (fun i => t (.inl i)))
        (graftNodeIndexEquiv r (fun i => t (.inr i))))).trans
      (graftNodeShuffle (CubicIndex l) (CubicIndex r) (LeafNodeIndex l) (LeafNodeIndex r)
        (fun i => NodeIndex (t i)))

/-- An inserted node has its branch address appended to the original
leaf address. A retained vertex has exactly its original address. -/
theorem graftNodeIndexEquiv_address (s : Shape) (t : LeafNodeIndex s → Shape)
    (z : NodeIndex (graftLeafShapes s t)) :
    nodeAddress (graftLeafShapes s t) z =
      match graftNodeIndexEquiv s t z with
      | .inl i => nodeAddress s (embedCubicNode s i)
      | .inr ⟨i,v⟩ => nodeAddress s (embedLeafNode s i) ++ nodeAddress (t i) v := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases z with j | (z | z)
    · rfl
    · have h := hl (fun i => t (.inl i)) z
      cases hE : graftNodeIndexEquiv l (fun i => t (.inl i)) z with
      | inl i =>
        rw [hE] at h
        simp only [graftNodeIndexEquiv, Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk,
          Sum.map_inl, Sum.map_inr, graftNodeShuffle, hE]
        exact congrArg (List.cons false) h
      | inr p =>
        rcases p with ⟨i,v⟩
        rw [hE] at h
        simp only [graftNodeIndexEquiv, Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk,
          Sum.map_inl, Sum.map_inr, graftNodeShuffle, hE]
        exact congrArg (List.cons false) h
    · have h := hr (fun i => t (.inr i)) z
      cases hE : graftNodeIndexEquiv r (fun i => t (.inr i)) z with
      | inl i =>
        rw [hE] at h
        simp only [graftNodeIndexEquiv, Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk,
          Sum.map_inl, Sum.map_inr, graftNodeShuffle, hE]
        exact congrArg (List.cons true) h
      | inr p =>
        rcases p with ⟨i,v⟩
        rw [hE] at h
        simp only [graftNodeIndexEquiv, Equiv.trans_apply, Equiv.sumCongr, Equiv.coe_fn_mk,
          Sum.map_inl, Sum.map_inr, graftNodeShuffle, hE]
        exact congrArg (List.cons true) h

theorem graftNodeIndexEquiv_inserted_leaf (s : Shape) (t : LeafNodeIndex s → Shape)
    (i : LeafNodeIndex s) (q : LeafNodeIndex (t i)) :
    ∃ j : LeafNodeIndex (graftLeafShapes s t),
      graftNodeIndexEquiv s t (embedLeafNode (graftLeafShapes s t) j) =
        .inr ⟨i,embedLeafNode (t i) q⟩ := by
  induction s with
  | nil => cases i; exact ⟨q,rfl⟩
  | node u l r hl hr =>
    cases u
    cases i with
    | inl i =>
      obtain ⟨j,hj⟩ := hl (fun i => t (.inl i)) i q
      refine ⟨.inl j,?_⟩
      change graftNodeIndexEquiv (.node () l r) t
        (.inr (.inl (embedLeafNode (graftLeafShapes l fun i => t (.inl i)) j))) = _
      simp only [graftNodeIndexEquiv,Equiv.trans_apply,Equiv.sumCongr,
        Equiv.coe_fn_mk,Sum.map_inr,Sum.map_inl,graftNodeShuffle,hj] <;> rfl
    | inr i =>
      obtain ⟨j,hj⟩ := hr (fun i => t (.inr i)) i q
      refine ⟨.inr j,?_⟩
      change graftNodeIndexEquiv (.node () l r) t
        (.inr (.inr (embedLeafNode (graftLeafShapes r fun i => t (.inr i)) j))) = _
      simp only [graftNodeIndexEquiv,Equiv.trans_apply,Equiv.sumCongr,
        Equiv.coe_fn_mk,Sum.map_inr,graftNodeShuffle,hj] <;> rfl

end WP.V5.Brownian.BC.FiniteForestCoding
