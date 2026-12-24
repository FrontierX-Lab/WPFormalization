import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRecordedUpperChildRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestChildPlanarRankTransport

/-! Move the original selected complete child into the incoming slot
while retaining the precise local planar rank of the physical root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySideBaseProposal
open NativeTVApplication RootPrefixGeometry WP.V5.Brownian.BC.Geometry

private theorem leafNodeOrder_val_cast {A B : FiniteTree} (h : A = B) (i : LeafNodeIndex A.1) :
    (leafNodeOrder B.1 (cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) h) i)).val =
      (leafNodeOrder A.1 i).val := by
  subst B
  rfl

private theorem leafNodeIndex_cast_roundtrip {A B : FiniteTree} (h : A = B)
    (i : LeafNodeIndex B.1) :
    cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) h)
      (cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) h.symm) i) = i := by
  subst B
  rfl

private theorem forestIncomingChildPlanarRank_atPort (d : FiniteForestSeed)
    (hBlack : ¬ RootPortRed d.1) (p : BlackPort d.1)
    (hPort : (⟨.inl (), hBlack⟩ : BlackPort d.1) = p) (i : LeafNodeIndex (d.2.2 p).1) :
    (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val =
      (leafNodeOrder (d.2.2 p).1 i).val := by
  subst p
  let p : BlackPort d.1 := ⟨.inl (), hBlack⟩
  let hUp : forestUpTree d = d.2.2 p := forestSlotTree_black d (.inl ()) hBlack
  let j := cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) hUp.symm) i
  have hJ := leafNodeIndex_cast_roundtrip hUp i
  have hRank := forestIncomingChildPlanarRank d hBlack j
  change (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p)
    (cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) hUp) j))).val.val = _ at hRank
  change cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) hUp) j = i at hJ
  rw [hJ] at hRank
  exact hRank.trans (leafNodeOrder_val_cast hUp.symm i)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3500 in
-- Changing the patch chart transports the dependent local leaf index.
/-- In the chart where the selected original child is incoming, the
same finite physical root has the actual local planar rank with which it began. -/
theorem actual_forest_rotate_childPlanarRank_into_upper (d : FiniteForestSeed)
    (p : BlackPort d.1) (i : LeafNodeIndex (d.2.2 p).1)
    (hCells : ForestCellSupport d)
    (hNoRight : noRightCubicAngles (forestRerootTree d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val)) :
    ∃ m : ℕ, let g := (successorFiniteForest^[m]) d
      ∃ l : Fin ((fullForestTree g).1.numLeaves + 1),
        forestLeafCount g = forestLeafCount d ∧
        forestRerootTree g l.val = forestRerootTree d
          (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val ∧
        ¬ RootPortRed g.1 ∧ ForestCellSupport g ∧
        forestUpTree g = d.2.2 p ∧ l.val = (leafNodeOrder (d.2.2 p).1 i).val := by
  generalize hr : (leafOrder d.1.shape p.val).val = rank
  induction rank using Nat.strong_induction_on generalizing d with
  | h rank ih =>
    let v := actualChildPlanarLeafEquiv (d.2.2 p) i
    let k := (forestChildPhysicalRankEquiv d p v).val
    change noRightCubicAngles (forestRerootTree d k.val) at hNoRight
    by_cases hp : p.val = .inl ()
    · have hBlack : ¬ RootPortRed d.1 := by
        change d.1.redLeaf ≠ some (.inl ())
        rw [← hp]
        exact p.property
      have hPort : (⟨.inl (),hBlack⟩ : BlackPort d.1) = p := Subtype.ext hp.symm
      have hUp : forestUpTree d = d.2.2 p := by
        change forestSlotTree d (.inl ()) = d.2.2 p
        rw [forestSlotTree_black d (.inl ()) hBlack, hPort]
      refine ⟨0, k, rfl, rfl, hBlack, hCells, hUp, ?_⟩
      exact forestIncomingChildPlanarRank_atPort d hBlack p hPort i
    · have hIndex : ∃ j, p.val = .inr j := by
        cases h : p.val with
        | inl u =>
          cases u
          exact (hp h).elim
        | inr j => exact ⟨j,rfl⟩
      obtain ⟨j,hp⟩ := hIndex
      let g := successorFiniteForest d
      let p' := successorBlackPortEquiv d.1 p
      let hEq : d.2.2 p = g.2.2 p' := (successorForestChildren_apply d.1 d.2.2 p).symm
      let i' := cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) hEq) i
      let k' := (forestChildPhysicalRankEquiv g p' (actualChildPlanarLeafEquiv (g.2.2 p') i')).val
      have hK : successorPhysicalLeafRank d k = k' := successorForestChildPlanarRank d p i
      have hPatch := forestPatch_noRight_of_reroot d k.val hNoRight
      have hNext := (successorFiniteForest_cells_iff d hPatch).2 hCells
      have hTree : forestRerootTree g k'.val = forestRerootTree d k.val := by
        rw [← hK]
        exact (successorPhysicalLeafRank_same_root_and_mark d hCells.1 hNext.1 k).1
      have hLt : (leafOrder g.1.shape p'.val).val < rank := by
        change (leafOrder (successorShape d.1.shape)
          (successorLeafEquiv d.1.shape p.val)).val < rank
        rw [successorLeafOrdered_rank,hp,inverseRotate_nonroot]
        rw [hp,leafOrder_nonroot_val] at hr
        change (leafNodeOrder d.1.shape j).val < rank
        omega
      obtain ⟨m,l,hSize,hRoot,hBlack,hSupport,hChild,hRank⟩ :=
        ih _ hLt g p' i' hNext (hTree.symm ▸ hNoRight) rfl
      have hIter : (successorFiniteForest^[m]) g = (successorFiniteForest^[m+1]) d := by
        rw [Function.iterate_succ_apply]
      let l' : Fin ((fullForestTree ((successorFiniteForest^[m+1]) d)).1.numLeaves + 1) :=
        ⟨l.val,by rw [← hIter]; exact l.isLt⟩
      refine ⟨m+1,l',?_,?_,?_,?_,?_,?_⟩ <;> (try dsimp only [l']) <;> (try rw [← hIter])
      · exact hSize.trans (successorFiniteForest_leafCount d)
      · exact hRoot.trans hTree
      · exact hBlack
      · exact hSupport
      · exact hChild.trans hEq.symm
      · exact hRank.trans (leafNodeOrder_val_cast hEq i)

end WP.V5.Brownian.BC.FiniteForestCoding
