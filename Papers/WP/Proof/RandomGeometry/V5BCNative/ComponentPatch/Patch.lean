import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.RedPosition

/-! The patch uses precisely the retained skeleton coordinates. The optional
incoming red leaf is the original root vertex, never a synthetic red port.
An actual-component/root-mark law is not an extra field of this construction. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentPatch
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning

def candidatePatch (c : CroppedTree) (incomingRed : Bool) : PatchShape where
  shape := (skeletonCell c).1
  redLeaf := if incomingRed then some (Sum.inl ()) else (firstRed c).map Sum.inr

def candidateAngles (c : CroppedTree) (incomingRed : Bool) :
    Coordinates (candidatePatch c incomingRed).shape := (skeletonCell c).2

theorem candidate_cell_exact (c : CroppedTree) (incomingRed : Bool) :
    (⟨(candidatePatch c incomingRed).shape,candidateAngles c incomingRed⟩ : FiniteTree)=skeletonCell c := rfl

theorem candidate_decode_exact (c : CroppedTree) (incomingRed : Bool) :
    decode (candidatePatch c incomingRed).shape (candidateAngles c incomingRed)=skeleton c :=
  decode_pack (skeleton c)

theorem candidate_redBit_false (c : CroppedTree) (hc : retainedRedLeaves c≤1) :
    redBit (candidatePatch c false)=retainedRedLeaves c := by
  change (if ((firstRed c).map Sum.inr).isSome then 1 else 0)=retainedRedLeaves c
  simpa only [Option.isSome_map] using firstRed_count c hc

theorem candidate_redBit_true (c : CroppedTree) : redBit (candidatePatch c true)=1 := rfl

theorem candidate_redBit (c : CroppedTree) (incomingRed : Bool)
    (hc : retainedRedLeaves c≤1) (hin : incomingRed=true → retainedRedLeaves c=0) :
    redBit (candidatePatch c incomingRed)=retainedRedLeaves c+(if incomingRed then 1 else 0) := by
  cases incomingRed with
  | false => simpa only [Bool.false_eq_true,ite_false,add_zero] using candidate_redBit_false c hc
  | true => rw [candidate_redBit_true,hin rfl]; rfl

theorem candidate_associatedCount (c : CroppedTree) (incomingRed : Bool)
    (hc : retainedRedLeaves c≤1) (hin : incomingRed=true → retainedRedLeaves c=0) :
    associatedCount (candidatePatch c incomingRed)=
      retainedCubics c+retainedRedLeaves c+(if incomingRed then 1 else 0) := by
  rw [associatedCount_eq,candidate_redBit c incomingRed hc hin]
  change (skeletonCell c).1.numNodes+_= _
  rw [skeletonCell_cubics]
  omega

theorem candidate_totalDegree (c : CroppedTree) (incomingRed : Bool) :
    VertexRoot.totalDegree (candidatePatch c incomingRed)=retainedCubics c+2 := by
  rw [VertexRoot.totalDegree,leafIndex_card]
  change (skeletonCell c).1.numLeaves+1= _
  rw [skeletonCell_leaf_count]

theorem candidate_blackPorts (c : CroppedTree) (incomingRed : Bool)
    (hc : retainedRedLeaves c≤1) (hin : incomingRed=true → retainedRedLeaves c=0) :
    blackPorts (candidatePatch c incomingRed)+retainedRedLeaves c+
      (if incomingRed then 1 else 0)=retainedCubics c+2 := by
  have h := blackPorts_redBit (candidatePatch c incomingRed)
  rw [candidate_redBit c incomingRed hc hin,candidate_totalDegree] at h
  omega

end WP.V5.Brownian.BC.ComponentPatch
