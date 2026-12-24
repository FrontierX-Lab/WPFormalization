import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicBoundaryOrder.BoundaryOrder

/-! The structurally recursive physical boundary map is exactly the fixed
cyclic rank transport used by all earlier native definitions. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem successorLeafOrdered_rank (s : Shape) (i : LeafIndex s) :
    (leafOrder (successorShape s) (successorLeafEquiv s i)).val =
      ((finRotate (s.numLeaves+1)).symm (leafOrder s i)).val := by
  have h := (leafOrder (successorShape s)).apply_symm_apply
    ((finCongr (congrArg (fun n => n+1) (successor_numLeaves s)).symm)
      ((finRotate (s.numLeaves+1)).symm (leafOrder s i)))
  exact congrArg Fin.val h

theorem inverseRotate_incoming (s : Shape) (u : Unit) :
    (finRotate (s.numLeaves+1)).symm (leafOrder s (Sum.inl u)) = Fin.last s.numLeaves := by
  apply (finRotate (s.numLeaves+1)).injective
  rw [Equiv.apply_symm_apply,finRotate_last]
  apply Fin.ext
  rfl

theorem inverseRotate_nonroot (s : Shape) (i : LeafNodeIndex s) :
    (finRotate (s.numLeaves+1)).symm (leafOrder s (Sum.inr i)) = (leafNodeOrder s i).castSucc := by
  apply (finRotate (s.numLeaves+1)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h := congrArg Fin.val (finRotate_of_lt (n := s.numLeaves) (leafNodeOrder s i).isLt)
  calc
    (leafOrder s (Sum.inr i)).val = 1+(leafNodeOrder s i).val := leafOrder_nonroot_val s i
    _ = (leafNodeOrder s i).val+1 := Nat.add_comm _ _
    _ = ((finRotate (s.numLeaves+1)) (leafNodeOrder s i).castSucc).val := h.symm

theorem successorLeaf_recursive_eq_ordered (s : Shape) : successorLeafRecursiveEquiv s = successorLeafEquiv s := by
  apply Equiv.ext
  intro i
  apply (leafOrder (successorShape s)).injective
  apply Fin.ext
  cases i with
  | inl u =>
    calc
      _ = s.numLeaves := successorLeafRecursive_incoming_rank s u
      _ = ((finRotate (s.numLeaves+1)).symm (leafOrder s (Sum.inl u))).val := by
        rw [inverseRotate_incoming]
        rfl
      _ = _ := (successorLeafOrdered_rank s (Sum.inl u)).symm
  | inr i =>
    calc
      _ = (leafNodeOrder s i).val := successorLeafRecursive_nonroot_rank s i
      _ = ((finRotate (s.numLeaves+1)).symm (leafOrder s (Sum.inr i))).val := by
        rw [inverseRotate_nonroot]
        rfl
      _ = _ := (successorLeafOrdered_rank s (Sum.inr i)).symm

end WP.V5.Brownian.BC.CyclicReroot
