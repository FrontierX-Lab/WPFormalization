import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.RedUnique
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Recursive proof of internal noncut and black-frontier cut decisions.
The node relation is the literal original finite-address relation. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible

def NodeCutRules (c : CroppedTree) : Prop :=
  ∀ (v w : NodeIndex (skeletonCell c).1) (j k : Fin 3),
    nodeDirected (skeletonCell c).1 v j w k →
      (physicalNode c v ∧ physicalNode c w → ¬(nodeHalf (skeleton c) v j ∧ nodeHalf (skeleton c) w k)) ∧
      (physicalNode c v ∧ ¬physicalNode c w → nodeHalf (skeleton c) v j ∧ nodeHalf (skeleton c) w k) ∧
      (¬physicalNode c v ∧ physicalNode c w → nodeHalf (skeleton c) v j ∧ nodeHalf (skeleton c) w k)

theorem nodeCutRules_redLeaf : NodeCutRules .redLeaf := by
  intro v w j k hd
  exact (nodeDirected_nil _ _ _ _ hd).elim

theorem nodeCutRules_blackLeaf (t : AngleTree) : NodeCutRules (.blackLeaf t) := by
  intro v w j k hd
  exact (nodeDirected_nil _ _ _ _ hd).elim

theorem nodeCutRules_cubic (ab : ℝ×ℝ) (l r : CroppedTree)
    (hL : NodeCutRules l) (hR : NodeCutRules r)
    (hcL : (headNonobtuse ab 1 ∧ nodeHalf (skeleton l) (nodeRootIndex (skeletonCell l).1) 0) ↔
      ¬physicalNode l (nodeRootIndex (skeletonCell l).1))
    (hcR : (headNonobtuse ab 2 ∧ nodeHalf (skeleton r) (nodeRootIndex (skeletonCell r).1) 0) ↔
      ¬physicalNode r (nodeRootIndex (skeletonCell r).1)) :
    NodeCutRules (.cubic ab l r) := by
  intro v w j k hd
  change nodeDirected (.node () (skeletonCell l).1 (skeletonCell r).1) v j w k at hd
  rcases v with v | (v | v)
  · rcases w with w | (w | w)
    · exact (nodeDirected_root_root _ _ _ _ _ _ hd).elim
    · obtain ⟨rfl,rfl,rfl⟩ := (nodeDirected_root_left _ _ _ _ _ _).mp hd
      change (True ∧ physicalNode l _ → ¬(headNonobtuse ab 1 ∧ nodeHalf (skeleton l) _ 0)) ∧
        (True ∧ ¬physicalNode l _ → headNonobtuse ab 1 ∧ nodeHalf (skeleton l) _ 0) ∧
        (¬True ∧ physicalNode l _ → headNonobtuse ab 1 ∧ nodeHalf (skeleton l) _ 0)
      tauto
    · obtain ⟨rfl,rfl,rfl⟩ := (nodeDirected_root_right _ _ _ _ _ _).mp hd
      change (True ∧ physicalNode r _ → ¬(headNonobtuse ab 2 ∧ nodeHalf (skeleton r) _ 0)) ∧
        (True ∧ ¬physicalNode r _ → headNonobtuse ab 2 ∧ nodeHalf (skeleton r) _ 0) ∧
        (¬True ∧ physicalNode r _ → headNonobtuse ab 2 ∧ nodeHalf (skeleton r) _ 0)
      tauto
  · rcases w with w | (w | w)
    · exact (nodeDirected_left_root _ _ _ _ _ _ hd).elim
    · exact hL v w j k ((nodeDirected_left_left _ _ _ _ _ _).mp hd)
    · exact (nodeDirected_left_right _ _ _ _ _ _ hd).elim
  · rcases w with w | (w | w)
    · exact (nodeDirected_right_root _ _ _ _ _ _ hd).elim
    · exact (nodeDirected_right_left _ _ _ _ _ _ hd).elim
    · exact hR v w j k ((nodeDirected_right_right _ _ _ _ _ _).mp hd)

theorem branch_root_cut_iff (a : ℝ) (t : AngleTree) (ht : positiveHead t) :
    (a≤Real.pi/2 ∧ nodeHalf (skeleton (if cutAt a t then .blackLeaf t else crop t))
      (nodeRootIndex (skeletonCell (if cutAt a t then .blackLeaf t else crop t)).1) 0) ↔
      ¬physicalNode (if cutAt a t then .blackLeaf t else crop t)
        (nodeRootIndex (skeletonCell (if cutAt a t then .blackLeaf t else crop t)).1) := by
  apply (and_congr Iff.rfl (nodeHalf_root_iff _ (branch_positiveHead a t ht))).trans
  apply (branch_cutAt_exact a t).trans
  by_cases hc : cutAt a t
  · rw [ite_eq_left hc]
    exact iff_of_true hc (by intro hf; exact hf)
  · rw [ite_eq_right hc]
    exact iff_of_false hc (not_not.mpr (physicalNode_crop_root t))

theorem nodeCutRules_crop (t : AngleTree) : allPositive t → NodeCutRules (crop t) := by
  induction t with
  | nil => intro ht; exact nodeCutRules_redLeaf
  | node ab l r hl hr =>
    rintro ⟨hab,hL,hR⟩
    have hpl := allPositive_positiveHead l hL
    have hpr := allPositive_positiveHead r hR
    have hsL : NodeCutRules (if cutAt ab.1 l then .blackLeaf l else crop l) := by
      by_cases hc : cutAt ab.1 l
      · rw [ite_eq_left hc]; exact nodeCutRules_blackLeaf l
      · rw [ite_eq_right hc]; exact hl hL
    have hsR : NodeCutRules (if cutAt ab.2 r then .blackLeaf r else crop r) := by
      by_cases hc : cutAt ab.2 r
      · rw [ite_eq_left hc]; exact nodeCutRules_blackLeaf r
      · rw [ite_eq_right hc]; exact hr hR
    apply nodeCutRules_cubic ab _ _ hsL hsR
    · rw [headNonobtuse_left_iff ab hab]
      exact branch_root_cut_iff ab.1 l hpl
    · rw [headNonobtuse_right_iff ab hab]
      exact branch_root_cut_iff ab.2 r hpr

end WP.V5.Brownian.BC.ComponentCuts
