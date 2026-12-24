import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCriticalBranch

/-! Each one-sided run in the original finite contour starts at a
literal depth-first rank of the same finite tree shape. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

/-- List all actual vertex subtrees in depth-first order. There is one
entry per vertex, including each genuine old folded leaf. -/
def contourSubtreeShapes : Shape → List Shape
  | .nil => [.nil]
  | .node () l r => (.node () l r) :: (contourSubtreeShapes l ++ contourSubtreeShapes r)

@[simp] theorem contourSubtreeShapes_length (s : Shape) :
    (contourSubtreeShapes s).length + 1 = 2*s.numLeaves := by
  induction s with
  | nil => rfl
  | node u l r ihl ihr =>
    cases u
    simp only [contourSubtreeShapes,List.length_cons,List.length_append,BinaryTree.numLeaves]
    omega

/-- A hit at a depth-first rank reads the actual subtree sitting there. -/
def contourRankHits (P : Shape → Prop) [DecidablePred P] (j : ℕ) (s : Shape) : Bool :=
  ((contourSubtreeShapes s)[j]?).any (fun t => decide (P t))

theorem contourRankHits_index_lt {P : Shape → Prop} [DecidablePred P]
    {s : Shape} {j : ℕ} (h : contourRankHits P j s = true) : j < (contourSubtreeShapes s).length := by
  unfold contourRankHits at h
  by_contra! hn
  rw [List.getElem?_eq_none hn] at h
  contradiction

/-- Either the next rank lies on the left child, or it passes its exact
number of vertices and reads a rank of the right child. -/
theorem contourRankHits_succ_node (P : Shape → Prop) [DecidablePred P]
    (i : ℕ) (l r : Shape) :
    contourRankHits P (i+1) (.node () l r) =
      if i < (contourSubtreeShapes l).length then contourRankHits P i l
      else contourRankHits P (i-(contourSubtreeShapes l).length) r := by
  simp only [contourRankHits,contourSubtreeShapes,List.getElem?_cons_succ]
  split
  · rename_i h
    rw [List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (Nat.le_of_not_gt h)]

/-- Any long leaf-free original interval yields a long extreme run at
one of the original depth-first ranks. -/
theorem maxExtremeBranchLength_has_contourRank_of_pos (s : Shape) (x : Coordinates s)
    {k : ℕ} (hK : 0 < k) (hMax : k ≤ maxExtremeBranchLength (decode s x)) :
    ∃ b j, j < (contourSubtreeShapes s).length ∧
      contourRankHits (fun t => k ≤ extremeBranchOfShape b t) j s = true := by
  induction s with
  | nil =>
    have hn : k ≤ 0 := hMax
    omega
  | node u l r ihl ihr =>
    cases u
    dsimp only [decode,maxExtremeBranchLength] at hMax
    rcases le_max_iff.mp hMax with hsub | hroot
    · rcases le_max_iff.mp hsub with hl | hr
      · obtain ⟨b,j,hj,hHit⟩ := ihl _ hl
        refine ⟨b,j+1,?_,?_⟩
        · simp only [contourSubtreeShapes,List.length_cons,List.length_append]
          omega
        · rw [contourRankHits_succ_node]
          simpa only [hj,ite_true] using hHit
      · obtain ⟨b,j,hj,hHit⟩ := ihr _ hr
        refine ⟨b,(contourSubtreeShapes l).length+j+1,?_,?_⟩
        · simp only [contourSubtreeShapes,List.length_cons,List.length_append]
          omega
        · rw [contourRankHits_succ_node]
          have hnot : ¬ (contourSubtreeShapes l).length+j < (contourSubtreeShapes l).length := by omega
          simpa only [hnot,ite_false,Nat.add_sub_cancel_left] using hHit
    · have hOne (b : Bool)
          (hb : k ≤ extremeBranchLength b (.node (firstAngles l r x)
            (decode l (leftCoordinates l r x)) (decode r (rightCoordinates l r x)))) :
          ∃ b j, j < (contourSubtreeShapes (.node () l r)).length ∧
            contourRankHits (fun t => k ≤ extremeBranchOfShape b t) j (.node () l r) = true := by
        have hD : k ≤ extremeBranchLength b (decode (.node () l r) x) := hb
        rw [extremeBranchLength_decode] at hD
        exact ⟨b,0,by simp [contourSubtreeShapes],by simpa [contourRankHits,contourSubtreeShapes] using hD⟩
      rcases le_max_iff.mp hroot with hT | hF
      · exact hOne true hT
      · exact hOne false hF

end WP.V5.Brownian.BC
