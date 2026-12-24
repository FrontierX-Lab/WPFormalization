import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.RootHeadDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.RedCount
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Original head-component candidate. The implicit incoming leaf is marked
red exactly when its SAME actual root edge is not cut. This proves the local
root-edge decision and same-blob implication; full range equality with the
original quotient blob and the global marked law remain separate work. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentPatch
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning

theorem root_head_paired (t : AngleTree) :
    Paired (.inl (packAngleTree t)) (rootVertex _) 0 (headVertex t) 0 := by
  exact Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩

theorem root_head_cut_iff (t : AngleTree) (ht : positiveHead t) :
    CutPair (.inl (packAngleTree t)) (rootVertex _) 0 (headVertex t) 0 ↔ incomingNonobtuse t := by
  change (Paired _ _ _ _ _ ∧ True ∧ NonobtuseHalf _ (headVertex t) 0) ↔ _
  simp only [root_head_paired,true_and]
  exact (incomingNonobtuse_at _ _ t (headVertex_angles t) ht).symm

theorem rootHeadIncomingRed_iff_actual_noncut (t : AngleTree) (ht : positiveHead t) :
    rootHeadIncomingRed t=true ↔
      ¬CutPair (.inl (packAngleTree t)) (rootVertex _) 0 (headVertex t) 0 := by
  rw [root_head_cut_iff t ht]
  simp only [rootHeadIncomingRed,decide_eq_true_eq]

theorem root_head_same_blob_of_red (t : AngleTree) (ht : positiveHead t)
    (hr : rootHeadIncomingRed t=true) :
    blobProjection (.inl (packAngleTree t)) (rootVertex _)=
      blobProjection (.inl (packAngleTree t)) (headVertex t) := by
  apply (blobProjection_eq_iff _ _ _).mpr
  apply Relation.EqvGen.rel
  refine ⟨0,0,root_head_paired t,?_⟩
  intro hh
  exact ((rootHeadIncomingRed_iff_actual_noncut t ht).mp hr) ⟨root_head_paired t,hh⟩

theorem allPositive_positiveHead (t : AngleTree) (ht : allPositive t) : positiveHead t := by
  cases t with
  | nil => trivial
  | node ab l r => exact ht.1

theorem rootHead_no_second_red (t : AngleTree) (ht : allPositive t)
    (hr : rootHeadIncomingRed t=true) : retainedRedLeaves (crop t)=0 := by
  exact (crop_red_bound t ht).2 (of_decide_eq_true hr)

theorem rootHead_redBit (t : AngleTree) (ht : allPositive t) :
    redBit (rootHeadPatch t)=retainedRedLeaves (crop t)+(if rootHeadIncomingRed t then 1 else 0) := by
  exact candidate_redBit (crop t) (rootHeadIncomingRed t) (crop_red_bound t ht).1
    (rootHead_no_second_red t ht)

theorem rootHead_associatedCount (t : AngleTree) (ht : allPositive t) :
    associatedCount (rootHeadPatch t)=retainedCubics (crop t)+retainedRedLeaves (crop t)+
      (if rootHeadIncomingRed t then 1 else 0) := by
  exact candidate_associatedCount (crop t) (rootHeadIncomingRed t) (crop_red_bound t ht).1
    (rootHead_no_second_red t ht)

theorem rootHead_totalDegree (t : AngleTree) :
    VertexRoot.totalDegree (rootHeadPatch t)=retainedCubics (crop t)+2 :=
  candidate_totalDegree (crop t) (rootHeadIncomingRed t)

theorem rootHead_decode_exact (t : AngleTree) :
    decode (rootHeadPatch t).shape (rootHeadAngles t)=skeleton (crop t) :=
  candidate_decode_exact (crop t) (rootHeadIncomingRed t)


theorem rootHead_associatedCount_pos (t : AngleTree) (ht : allPositive t) :
    0<associatedCount (rootHeadPatch t) := by
  rw [rootHead_associatedCount t ht]
  cases t with
  | nil =>
    change 0<0+1+_
    omega
  | node ab l r =>
    change 0<(1+_+_)+_+_
    omega

/-- All original vertices are counted exactly once: the retained head patch,
complete cut descendants, and the separated incoming red vertex when cut.
The original incoming leaf is the explicit +1; nonroot leaf mass is unchanged. -/
theorem rootHead_vertex_balance (t : AngleTree) (ht : allPositive t) :
    associatedCount (rootHeadPatch t)+cutLeafMass (crop t)+cutCubicMass (crop t)+
      (if rootHeadIncomingRed t then 0 else 1)=t.numLeaves+t.numNodes+1 := by
  rw [rootHead_associatedCount t ht]
  have hl := crop_leaf_mass t
  have hc := crop_cubic_mass t
  cases he : rootHeadIncomingRed t <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] <;> omega

end WP.V5.Brownian.BC.ComponentPatch
