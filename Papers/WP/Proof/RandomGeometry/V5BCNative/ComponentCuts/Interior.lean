import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.NodeRules
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentAdmissible.CandidateRoot
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Exact physical-interior predicate for the candidate's SAME indexed
vertices, including the unique retained red leaf and original incoming leaf. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible

def physicalVertex (c : CroppedTree) (incomingRed : Bool) : VertexIndex (skeletonCell c).1 → Prop :=
  Sum.elim (fun _ => incomingRed=true) (physicalNode c)

theorem candidate_Interior_iff (c : CroppedTree) (incomingRed : Bool)
    (hc : retainedRedLeaves c≤1) (hin : incomingRed=true → retainedRedLeaves c=0)
    (v : VertexIndex (skeletonCell c).1) :
    IsInterior (candidatePatch c incomingRed) v ↔ physicalVertex c incomingRed v := by
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv (skeletonCell c).1).surjective v
  cases z with
  | inl i =>
    apply iff_of_true (isInterior_cubic (candidatePatch c incomingRed) i)
    rw [vertexPartition_cubic]
    exact physicalNode_cubic c i
  | inr i =>
    apply (isInterior_leaf_iff (candidatePatch c incomingRed) i).trans
    rw [vertexPartition_leaf]
    cases i with
    | inl u =>
      cases u
      exact candidate_RootPortRed c incomingRed
    | inr i =>
      change (candidatePatch c incomingRed).redLeaf=some (Sum.inr i) ↔
        physicalNode c (embedLeafNode (skeletonCell c).1 i)
      apply Iff.trans Iff.rfl ?_
      cases incomingRed with
      | false =>
        have hm : (firstRed c).map (Sum.inr : LeafNodeIndex (skeletonCell c).1 → LeafIndex (skeletonCell c).1)=some (Sum.inr i) ↔ firstRed c=some i := by
          cases he : firstRed c <;> simp [he]
        exact hm.trans ((firstRed_eq_iff c hc i).trans (physicalNode_leaf_iff c i).symm)
      | true =>
        apply iff_of_false (by simp [candidatePatch])
        intro h
        have hp := redLeafAt_positive c i ((physicalNode_leaf_iff c i).mp h)
        have hz := hin rfl
        omega

end WP.V5.Brownian.BC.ComponentCuts
