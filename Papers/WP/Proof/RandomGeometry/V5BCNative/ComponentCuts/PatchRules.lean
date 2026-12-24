import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.Interior
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.PatchCutDefinitions
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Actual patch cut rules are computed from the SAME pruning and angular
incidence, rather than assumed as a representation/classical Source field. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible

theorem candidate_directed_rules (c : CroppedTree) (b : Bool)
    (hN : NodeCutRules c) (hhead : physicalNode c (nodeRootIndex (skeletonCell c).1))
    (hroot : nodeHalf (skeleton c) (nodeRootIndex (skeletonCell c).1) 0 ↔ ¬b=true)
    (v w : VertexIndex (skeletonCell c).1) (j k : Fin 3)
    (hd : indexedDirected (skeletonCell c).1 v j w k) :
    (physicalVertex c b v ∧ physicalVertex c b w → ¬(angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k)) ∧
    (physicalVertex c b v ∧ ¬physicalVertex c b w → angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k) ∧
    (¬physicalVertex c b v ∧ physicalVertex c b w → angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k) := by
  cases v with
  | inl v =>
    cases w with
    | inl w => exact (indexedDirected_to_incoming _ _ _ _ _ hd).elim
    | inr w =>
      obtain ⟨rfl,rfl,rfl⟩ := (indexedDirected_incoming _ _ _ _ _).mp hd
      change (b=true ∧ physicalNode c _ → ¬(True ∧ nodeHalf (skeleton c) _ 0)) ∧
        (b=true ∧ ¬physicalNode c _ → True ∧ nodeHalf (skeleton c) _ 0) ∧
        (¬b=true ∧ physicalNode c _ → True ∧ nodeHalf (skeleton c) _ 0)
      tauto
  | inr v =>
    cases w with
    | inl w => exact (indexedDirected_to_incoming _ _ _ _ _ hd).elim
    | inr w => exact hN v w j k ((indexedDirected_nodes _ _ _ _ _).mp hd)

theorem candidate_PatchCutRules (c : CroppedTree) (b : Bool)
    (hc : retainedRedLeaves c≤1) (hin : b=true → retainedRedLeaves c=0)
    (hN : NodeCutRules c) (hhead : physicalNode c (nodeRootIndex (skeletonCell c).1))
    (hroot : nodeHalf (skeleton c) (nodeRootIndex (skeletonCell c).1) 0 ↔ ¬b=true) :
    PatchCutRules (candidatePatch c b) (candidateAngles c b) := by
  intro v w j k hp
  have hpair := (actual_Paired_indexed (skeletonCell c) v j w k).mp hp
  have hhalf : CutPair (.inl (skeletonCell c)) (vertexIndexEquiv (skeletonCell c) v) j
      (vertexIndexEquiv (skeletonCell c) w) k ↔
      angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k :=
    (actual_CutPair_angular (skeleton c) v w j k).trans (and_iff_right hpair)
  have hr :
      (physicalVertex c b v ∧ physicalVertex c b w → ¬(angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k)) ∧
      (physicalVertex c b v ∧ ¬physicalVertex c b w → angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k) ∧
      (¬physicalVertex c b v ∧ physicalVertex c b w → angularHalf (skeleton c) v j ∧ angularHalf (skeleton c) w k) := by
    rcases hpair with hd | hd
    · exact candidate_directed_rules c b hN hhead hroot v w j k hd
    · have hh := candidate_directed_rules c b hN hhead hroot w v k j hd
      tauto
  have hIv := candidate_Interior_iff c b hc hin v
  have hIw := candidate_Interior_iff c b hc hin w
  constructor
  · rintro ⟨hv,hw⟩ hcut
    exact hr.1 ⟨hIv.mp hv,hIw.mp hw⟩ (hhalf.mp hcut)
  constructor
  · rintro ⟨hv,hw⟩
    exact hhalf.mpr (hr.2.1 ⟨hIv.mp hv,fun h => hw (hIw.mpr h)⟩)
  · rintro ⟨hv,hw⟩
    exact hhalf.mpr (hr.2.2 ⟨fun h => hv (hIv.mpr h),hIw.mp hw⟩)

theorem rootHead_nodeHalf_root_iff (t : AngleTree) (ht : allPositive t) :
    nodeHalf (skeleton (crop t)) (nodeRootIndex (skeletonCell (crop t)).1) 0 ↔ ¬rootHeadIncomingRed t=true := by
  apply (nodeHalf_root_iff _ (positiveHead_skeleton_crop t (allPositive_positiveHead t ht))).trans
  apply (incomingNonobtuse_skeleton_crop t).trans
  simp only [rootHeadIncomingRed,decide_eq_true_eq,not_not]

theorem rootHead_PatchCutRules (t : AngleTree) (ht : allPositive t) :
    PatchCutRules (rootHeadPatch t) (rootHeadAngles t) :=
  candidate_PatchCutRules (crop t) (rootHeadIncomingRed t) (crop_red_bound t ht).1
    (rootHead_no_second_red t ht) (nodeCutRules_crop t ht) (physicalNode_crop_root t)
    (rootHead_nodeHalf_root_iff t ht)


end WP.V5.Brownian.BC.ComponentCuts
