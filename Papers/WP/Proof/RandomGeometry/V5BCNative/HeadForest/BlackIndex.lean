import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.RedSelection

/-! Exact positions of saved COMPLETE cut descendants. These finite indices
are fixed fibers of the original crop, not a discrete sigma-algebra imposed
on varying real angle data, and never red physical vertices. -/
noncomputable section
namespace WP.V5.Brownian.BC.HeadForest
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentCuts

def BlackIndex : CroppedTree→Type := CroppedTree.rec Empty (fun _ => Unit) (fun _ _ _ L R => L⊕R)

instance blackIndex_fintype : (c : CroppedTree) → Fintype (BlackIndex c) :=
  CroppedTree.rec (inferInstanceAs (Fintype Empty)) (fun _ => inferInstanceAs (Fintype Unit))
    (fun _ l r L R => by
      change Fintype (BlackIndex l) at L
      change Fintype (BlackIndex r) at R
      letI := L
      letI := R
      change Fintype (BlackIndex l⊕BlackIndex r)
      infer_instance)

def blackLeafNode : (c : CroppedTree) → BlackIndex c → LeafNodeIndex (skeletonCell c).1 :=
  CroppedTree.rec Empty.elim (fun _ => id) (fun _ _ _ L R => Sum.map L R)

def blackDescendant : (c : CroppedTree) → BlackIndex c → AngleTree :=
  CroppedTree.rec Empty.elim (fun t _ => t) (fun _ _ _ L R => Sum.elim L R)

theorem blackLeafNode_injective (c : CroppedTree) : Function.Injective (blackLeafNode c) := by
  induction c with
  | redLeaf => intro i; exact Empty.elim i
  | blackLeaf t => intro i j h; cases i; cases j; rfl
  | cubic ab l r hl hr =>
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hl (Sum.inl.inj h))
      | inr j => cases h
    | inr i =>
      cases j with
      | inl j => cases h
      | inr j => exact congrArg Sum.inr (hr (Sum.inr.inj h))

theorem blackLeafNode_not_red (c : CroppedTree) : ∀ i, ¬redLeafAt c (blackLeafNode c i) := by
  induction c with
  | redLeaf => intro i; exact Empty.elim i
  | blackLeaf t => intro i h; exact h
  | cubic ab l r hl hr =>
    intro i
    cases i with
    | inl i => exact hl i
    | inr i => exact hr i

theorem blackLeafNode_surjective_nonred (c : CroppedTree) : ∀ i : LeafNodeIndex (skeletonCell c).1,
    ¬redLeafAt c i → ∃ j : BlackIndex c, blackLeafNode c j=i := by
  induction c with
  | redLeaf => intro i h; exact (h trivial).elim
  | blackLeaf t => intro i h; exact ⟨i,rfl⟩
  | cubic ab l r hl hr =>
    intro i hi
    cases i with
    | inl i =>
      obtain ⟨j,hj⟩ := hl i hi
      exact ⟨Sum.inl j,congrArg Sum.inl hj⟩
    | inr i =>
      obtain ⟨j,hj⟩ := hr i hi
      exact ⟨Sum.inr j,congrArg Sum.inr hj⟩

theorem blackDescendant_leafsum (c : CroppedTree) :
    ∑ j : BlackIndex c, (blackDescendant c j).numLeaves=cutLeafMass c := by
  induction c with
  | redLeaf => change (∑ j : Empty, _)=0; exact Finset.sum_empty
  | blackLeaf t => change (∑ j : Unit, t.numLeaves)=t.numLeaves; simp
  | cubic ab l r hl hr =>
    change (∑ j : BlackIndex l⊕BlackIndex r, ((Sum.elim (blackDescendant l) (blackDescendant r)) j).numLeaves)=
      cutLeafMass l+cutLeafMass r
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) hl hr

theorem pack_leaf_count (t : AngleTree) : (packAngleTree t).1.numLeaves=t.numLeaves := by
  induction t with
  | nil => rfl
  | node ab l r hl hr => exact congrArg₂ (·+·) hl hr

end WP.V5.Brownian.BC.HeadForest
