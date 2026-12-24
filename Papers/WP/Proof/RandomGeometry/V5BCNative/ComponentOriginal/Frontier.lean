import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.PatchRules
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.LeafEdges
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Every actual cut frontier has a nonobtuse ORIGINAL incoming half-angle.
Thus the black stub agrees with that original endpoint at its only incident
skeleton side; it is not assigned a free original metric/geometry decoder. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentOriginal
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts

def GoodFrontier : CroppedTree→Prop :=
  CroppedTree.rec True (fun t => positiveHead t ∧ incomingNonobtuse t) (fun _ _ _ L R => L ∧ R)

theorem goodFrontier_crop (t : AngleTree) : allPositive t → GoodFrontier (crop t) := by
  induction t with
  | nil => intro ht; trivial
  | node ab l r hl hr =>
    rintro ⟨hab,hL,hR⟩
    constructor
    · by_cases hc : cutAt ab.1 l
      · rw [ite_eq_left hc]
        exact ⟨allPositive_positiveHead l hL,hc.2⟩
      · rw [ite_eq_right hc]; exact hl hL
    · by_cases hc : cutAt ab.2 r
      · rw [ite_eq_left hc]
        exact ⟨allPositive_positiveHead r hR,hc.2⟩
      · rw [ite_eq_right hc]; exact hr hR

theorem restored_leaf_nodeHalf (c : CroppedTree) : GoodFrontier c → ∀ i : LeafNodeIndex (skeletonCell c).1,
    nodeHalf (restore c) (restoreNode c (embedLeafNode (skeletonCell c).1 i)) 0 := by
  induction c with
  | redLeaf => intro hc i; trivial
  | blackLeaf t => intro hc i; exact (nodeHalf_root_iff t hc.1).mpr hc.2
  | cubic ab l r hl hr =>
    intro hc i
    cases i with
    | inl i => exact hl hc.1 i
    | inr i => exact hr hc.2 i

theorem actual_restored_leaf_half_zero (c : CroppedTree) (hc : GoodFrontier c)
    (i : LeafNodeIndex (skeletonCell c).1) :
    NonobtuseHalf (.inl (restoredCell c))
      (restoreGeometricVertex c (actualLeafVertex (skeletonCell c) (Sum.inr i))) 0 := by
  change NonobtuseHalf (.inl (restoredCell c)) (vertexIndexEquiv (restoredCell c)
    (restoreVertex c ((vertexIndexEquiv (skeletonCell c)).symm
      (vertexIndexEquiv (skeletonCell c) (vertexPartitionEquiv (skeletonCell c).1 (Sum.inr (Sum.inr i))))))) 0
  rw [Equiv.symm_apply_apply,vertexPartition_leaf]
  exact (actual_nodeHalf (restore c) (restoreNode c (embedLeafNode (skeletonCell c).1 i)) 0).mpr
    (restored_leaf_nodeHalf c hc i)

theorem indexedPaired_leaf_zero (s : Shape) (i : LeafIndex s) (w : VertexIndex s) (j k : Fin 3)
    (hp : indexedPaired s (embedLeaf s i) j w k) : j=0 := by
  cases i with
  | inl i =>
    cases w with
    | inl w => exact (indexedPaired_incoming_incoming _ _ _ _ _ hp).elim
    | inr w => exact ((indexedPaired_incoming _ _ _ _ _).mp hp).1
  | inr i =>
    cases w with
    | inl w => exact ((indexedPaired_incoming _ _ _ _ _).mp hp.symm).2.1
    | inr w =>
      have hn := (indexedPaired_nodes _ _ _ _ _).mp hp
      rcases hn with hn | hn
      · exact (nodeDirected_from_leaf s i w j k hn).elim
      · exact hn.1

end WP.V5.Brownian.BC.ComponentOriginal
