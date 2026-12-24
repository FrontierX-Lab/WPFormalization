import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.Frontier
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.RedCount

/-! The original crop removes exactly the attached finite black trees on an
admissible black-rooted blob cell. All internal angles and each red leaf are
preserved when reconstructing the whole finite tree. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentCuts ComponentOriginal
open WP.V5.Brownian.BC.Geometry

private theorem nodeCutRules_of_candidate (c : CroppedTree) (redIn : Bool)
    (hRed : retainedRedLeaves c ≤ 1) (hIncoming : redIn = true → retainedRedLeaves c = 0)
    (h : PatchCutRules (candidatePatch c redIn) (candidateAngles c redIn)) :
    NodeCutRules c := by
  intro v w j k hd
  let s := (skeletonCell c).1
  have hIndex : indexedPaired s (.inr v) j (.inr w) k :=
    Or.inl ((indexedDirected_nodes s v j w k).mpr hd)
  have hPair := (actual_Paired_indexed (skeletonCell c) (.inr v) j (.inr w) k).mpr hIndex
  have hCut : CutPair (.inl (skeletonCell c))
      (vertexIndexEquiv (skeletonCell c) (.inr v)) j
      (vertexIndexEquiv (skeletonCell c) (.inr w)) k ↔
      nodeHalf (skeleton c) v j ∧ nodeHalf (skeleton c) w k :=
    (actual_CutPair_angular (skeleton c) (.inr v) (.inr w) j k).trans (and_iff_right hIndex)
  have hI := candidate_Interior_iff c redIn hRed hIncoming
  have hRules := h (.inr v) (.inr w) j k hPair
  simp only [hI,physicalVertex,Sum.elim_inr] at hRules
  let D := CutPair (.inl (skeletonCell c))
    (vertexIndexEquiv (skeletonCell c) (.inr v)) j (vertexIndexEquiv (skeletonCell c) (.inr w)) k
  change (physicalNode c v ∧ physicalNode c w → ¬D) ∧
    (physicalNode c v ∧ ¬physicalNode c w → D) ∧
    (¬physicalNode c v ∧ physicalNode c w → D) at hRules
  have hD : D ↔ nodeHalf (skeleton c) v j ∧ nodeHalf (skeleton c) w k := hCut
  rw [hD] at hRules
  exact hRules

private theorem incomingNonobtuse_restore (c : CroppedTree) (h : GoodFrontier c) :
    incomingNonobtuse (restore c) ↔ incomingNonobtuse (skeleton c) := by
  cases c with
  | redLeaf => rfl
  | blackLeaf t => exact iff_of_true h.2 trivial
  | cubic ab l r => rfl

private theorem nodeCutRules_cubic_children (ab : ℝ × ℝ) (l r : CroppedTree)
    (h : NodeCutRules (.cubic ab l r)) :
    NodeCutRules l ∧ NodeCutRules r ∧
    ((headNonobtuse ab 1 ∧ nodeHalf (skeleton l) (nodeRootIndex (skeletonCell l).1) 0) ↔
      ¬ physicalNode l (nodeRootIndex (skeletonCell l).1)) ∧
    ((headNonobtuse ab 2 ∧ nodeHalf (skeleton r) (nodeRootIndex (skeletonCell r).1) 0) ↔
      ¬ physicalNode r (nodeRootIndex (skeletonCell r).1)) := by
  let s := (skeletonCell l).1
  let t := (skeletonCell r).1
  refine ⟨?_,?_,?_,?_⟩
  · intro v w j k hd
    exact h (.inr (.inl v)) (.inr (.inl w)) j k
      ((nodeDirected_left_left s t v w j k).mpr hd)
  · intro v w j k hd
    exact h (.inr (.inr v)) (.inr (.inr w)) j k
      ((nodeDirected_right_right s t v w j k).mpr hd)
  · have h' := h (.inl ()) (.inr (.inl (nodeRootIndex s))) 1 0
      ((nodeDirected_root_left s t () (nodeRootIndex s) 1 0).mpr ⟨rfl,rfl,rfl⟩)
    change (True ∧ physicalNode l _ → ¬(headNonobtuse ab 1 ∧ nodeHalf (skeleton l) _ 0)) ∧
      (True ∧ ¬physicalNode l _ → headNonobtuse ab 1 ∧ nodeHalf (skeleton l) _ 0) ∧
      (¬True ∧ physicalNode l _ → headNonobtuse ab 1 ∧ nodeHalf (skeleton l) _ 0) at h'
    tauto
  · have h' := h (.inl ()) (.inr (.inr (nodeRootIndex t))) 2 0
      ((nodeDirected_root_right s t () (nodeRootIndex t) 2 0).mpr ⟨rfl,rfl,rfl⟩)
    change (True ∧ physicalNode r _ → ¬(headNonobtuse ab 2 ∧ nodeHalf (skeleton r) _ 0)) ∧
      (True ∧ ¬physicalNode r _ → headNonobtuse ab 2 ∧ nodeHalf (skeleton r) _ 0) ∧
      (¬True ∧ physicalNode r _ → headNonobtuse ab 2 ∧ nodeHalf (skeleton r) _ 0) at h'
    tauto

private theorem crop_restore_of_node_rules (c : CroppedTree) (hN : NodeCutRules c)
    (hG : GoodFrontier c) (hP : allPositive (skeleton c))
    (hRoot : physicalNode c (nodeRootIndex (skeletonCell c).1)) :
    crop (restore c) = c := by
  classical
  induction c with
  | redLeaf => rfl
  | blackLeaf t => exact hRoot.elim
  | cubic ab l r hl hr =>
    obtain ⟨hL,hR,hCutL,hCutR⟩ := nodeCutRules_cubic_children ab l r hN
    obtain ⟨hab,hPl,hPr⟩ := hP
    obtain ⟨hGl,hGr⟩ := hG
    have hLeft : cutAt ab.1 (restore l) ↔ ¬ physicalNode l (nodeRootIndex (skeletonCell l).1) := by
      have hNode : nodeHalf (skeleton l) (nodeRootIndex (skeletonCell l).1) 0 ↔
          incomingNonobtuse (skeleton l) :=
        nodeHalf_root_iff (skeleton l) (allPositive_positiveHead (skeleton l) hPl)
      rw [← hCutL,headNonobtuse_left_iff ab hab,hNode]
      exact and_congr Iff.rfl (incomingNonobtuse_restore l hGl)
    have hRight : cutAt ab.2 (restore r) ↔ ¬ physicalNode r (nodeRootIndex (skeletonCell r).1) := by
      have hNode : nodeHalf (skeleton r) (nodeRootIndex (skeletonCell r).1) 0 ↔
          incomingNonobtuse (skeleton r) :=
        nodeHalf_root_iff (skeleton r) (allPositive_positiveHead (skeleton r) hPr)
      rw [← hCutR,headNonobtuse_right_iff ab hab,hNode]
      exact and_congr Iff.rfl (incomingNonobtuse_restore r hGr)
    change CroppedTree.cubic ab
      (if cutAt ab.1 (restore l) then .blackLeaf (restore l) else crop (restore l))
      (if cutAt ab.2 (restore r) then .blackLeaf (restore r) else crop (restore r)) = _
    congr 1
    · by_cases h : physicalNode l (nodeRootIndex (skeletonCell l).1)
      · rw [ite_eq_right (fun ht => hLeft.mp ht h)]
        exact hl hL hGl hPl h
      · rw [ite_eq_left (hLeft.mpr h)]
        cases l with
        | redLeaf => exact (h trivial).elim
        | blackLeaf t => rfl
        | cubic a u v => exact (h trivial).elim
    · by_cases h : physicalNode r (nodeRootIndex (skeletonCell r).1)
      · rw [ite_eq_right (fun ht => hRight.mp ht h)]
        exact hr hR hGr hPr h
      · rw [ite_eq_left (hRight.mpr h)]
        cases r with
        | redLeaf => exact (h trivial).elim
        | blackLeaf t => rfl
        | cubic a u v => exact (h trivial).elim

/-- Both choices of incoming colour recover the physical head crop
provided the marked patch contains the first actual down-side vertex. -/
theorem crop_restore_of_patch_head_cell (c : CroppedTree) (redIn : Bool)
    (hRed : retainedRedLeaves c ≤ 1) (hIncoming : redIn = true → retainedRedLeaves c = 0)
    (hG : GoodFrontier c) (hCell : BlobPatchCell (candidatePatch c redIn) (candidateAngles c redIn))
    (hHead : physicalNode c (nodeRootIndex (skeletonCell c).1)) :
    crop (restore c) = c := by
  apply crop_restore_of_node_rules c (nodeCutRules_of_candidate c redIn hRed hIncoming hCell.2.2) hG
    ?_ hHead
  rw [← candidate_decode_exact c redIn]
  exact strict_decode_allPositive _ _ _ hCell.1

/-- Exact inverse for the ordinary root blob in the finite coordinate
graft. On a literal angular patch cell, every genuine finite black
payload is removed by the original cut and then returned unchanged. -/
theorem crop_restore_of_black_patch_cell (c : CroppedTree) (hRed : retainedRedLeaves c ≤ 1)
    (hG : GoodFrontier c)
    (hCell : BlobPatchCell (candidatePatch c false) (candidateAngles c false)) :
    crop (restore c) = c := by
  apply crop_restore_of_patch_head_cell c false hRed (by simp) hG hCell
  cases c with
  | redLeaf => trivial
  | blackLeaf t =>
    have hCount := hCell.2.1
    have he : associatedCount (candidatePatch (.blackLeaf t) false) = 0 :=
      candidate_associatedCount (.blackLeaf t) false hRed (by simp)
    rw [he] at hCount
    exact (lt_irrefl 0 hCount).elim
  | cubic ab l r => trivial

end WP.V5.Brownian.BC.OrdinaryOffspring
