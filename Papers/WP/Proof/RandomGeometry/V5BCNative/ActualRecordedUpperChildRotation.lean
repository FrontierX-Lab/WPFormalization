import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestChildRootRanks
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideActualFibreRotation

/-! Successive changes of the original patch boundary slot move the
physical root's retained child to the incoming slot, preserving the same
globally rooted angle tree and complete side count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySideBaseProposal
open NativeTVApplication RootPrefixGeometry WP.V5.Brownian.BC.Geometry

set_option maxHeartbeats 800000 in
-- Compare dependent leaf ranks and child coordinates through each original boundary successor.
/-- Rotate the literal original patch until the black child containing
this physical root is the incoming child. The rooted code, child, and
conditioned total size are carried by the original successor maps. -/
theorem actual_forest_rotate_physical_root_into_upper (d : FiniteForestSeed)
    (p : BlackPort d.1) (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (hSlot : forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = p.val)
    (hCells : ForestCellSupport d) (hNoRight : noRightCubicAngles (forestRerootTree d k.val)) :
    ∃ m : ℕ, let g := (successorFiniteForest^[m]) d
      ∃ l : Fin ((fullForestTree g).1.numLeaves + 1),
        forestLeafCount g = forestLeafCount d ∧
        forestRerootTree g l.val = forestRerootTree d k.val ∧
        ¬ RootPortRed g.1 ∧ ForestCellSupport g ∧
        forestUpTree g = d.2.2 p ∧ l.val < (forestUpTree g).1.numLeaves := by
  generalize hr : (leafOrder d.1.shape p.val).val = rank
  induction rank using Nat.strong_induction_on generalizing d with
  | h rank ih =>
    cases hp : p.val with
    | inl u =>
      cases u
      have hBlack : ¬ RootPortRed d.1 := by
        change d.1.redLeaf ≠ some (.inl ())
        rw [← hp]
        exact p.property
      refine ⟨0,k,rfl,rfl,hBlack,hCells,?_,?_⟩
      · change forestSlotTree d (.inl ()) = d.2.2 p
        rw [← hp,forestSlotTree_black d p.val p.property]
      · exact (forestPhysicalLeafAtRank_slot_incoming_iff d k).mp (hSlot.trans hp)
    | inr j =>
      let g := successorFiniteForest d
      let p' := successorBlackPortEquiv d.1 p
      let k' := successorPhysicalLeafRank d k
      have hPatch := forestPatch_noRight_of_reroot d k.val hNoRight
      have hNext := (successorFiniteForest_cells_iff d hPatch).2 hCells
      have hTree : forestRerootTree g k'.val = forestRerootTree d k.val :=
        (successorPhysicalLeafRank_same_root_and_mark d hCells.1 hNext.1 k).1
      have hSlot' : forestPhysicalLeafSlot g (forestPhysicalLeafAtRank g k') = p'.val :=
        (forestPhysicalLeafRank_slot_successor d k).trans (congrArg _ hSlot)
      have hLt : (leafOrder g.1.shape p'.val).val < rank := by
        change (leafOrder (successorShape d.1.shape)
          (successorLeafEquiv d.1.shape p.val)).val < rank
        rw [successorLeafOrdered_rank,hp,inverseRotate_nonroot]
        rw [hp,leafOrder_nonroot_val] at hr
        change (leafNodeOrder d.1.shape j).val < rank
        omega
      obtain ⟨m,l,hSize,hRoot,hBlack,hSupport,hChild,hRank⟩ :=
        ih _ hLt g p' k' hSlot' hNext (hTree.symm ▸ hNoRight) rfl
      have hIter : (successorFiniteForest^[m]) g = (successorFiniteForest^[m+1]) d := by
        rw [Function.iterate_succ_apply]
      let l' : Fin ((fullForestTree ((successorFiniteForest^[m+1]) d)).1.numLeaves + 1) :=
        ⟨l.val,by rw [← hIter]; exact l.isLt⟩
      refine ⟨m+1,l',?_,?_,?_,?_,?_,?_⟩ <;> (try dsimp only [l']) <;> rw [← hIter]
      · exact hSize.trans (successorFiniteForest_leafCount d)
      · exact hRoot.trans hTree
      · exact hBlack
      · exact hSupport
      · apply hChild.trans
        change successorForestChildren d.1 d.2.2 (successorBlackPortEquiv d.1 p) = d.2.2 p
        exact successorForestChildren_apply d.1 d.2.2 p
      · exact hRank

end WP.V5.Brownian.BC.FiniteForestCoding
