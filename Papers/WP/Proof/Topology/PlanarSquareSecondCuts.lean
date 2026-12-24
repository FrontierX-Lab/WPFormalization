import Papers.WP.Proof.Topology.PlanarSquareSides

noncomputable section
open Metric Set Schoenflies

namespace WP.Topology.PlanarSquareSecondCuts

abbrev leftPoint : Plane := Plane.mk (-1) 0
abbrev rightPoint : Plane := Plane.mk 1 0
abbrev leftCorner (h : ℝ) : Plane := Plane.mk (-1) h
abbrev rightCorner (h : ℝ) : Plane := Plane.mk 1 h

def threeSides (h : ℝ) : Set Plane :=
  (segment ℝ leftPoint (leftCorner h) ∪ segment ℝ (leftCorner h) (rightCorner h)) ∪
    segment ℝ (rightCorner h) rightPoint

lemma isPolygonal_threeSides (h : ℝ) : IsPolygonal (threeSides h) :=
  ((isPolygonal_segment _ _).union (isPolygonal_segment _ _)
    ⟨leftCorner h, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩).union
    (isPolygonal_segment _ _) ⟨rightCorner h, Or.inr (right_mem_segment ℝ _ _),
      left_mem_segment ℝ _ _⟩

lemma isArcBetween_threeSides (h : ℝ) (hh : h ≠ 0) :
    IsArcBetween (threeSides h) leftPoint rightPoint := by
  have hleft : leftPoint ≠ leftCorner h := by
    intro he
    apply hh
    have he' := congrArg (fun z : Plane => z 1) he
    exact he'.symm
  have htop : leftCorner h ≠ rightCorner h := by
    intro he
    have he' := congrArg (fun z : Plane => z 0) he
    norm_num at he'
  have hright : rightCorner h ≠ rightPoint := by
    intro he
    exact hh (congrArg (fun z : Plane => z 1) he)
  have hmeet₁ : ∀ z ∈ segment ℝ leftPoint (leftCorner h),
      z ∈ segment ℝ (leftCorner h) (rightCorner h) → z = leftCorner h := by
    intro z hz hz'
    have hl := mem_segment_vert.mp hz
    have ht := mem_segment_horiz.mp hz'
    ext i
    fin_cases i
    · exact hl.1
    · exact ht.1
  have hmeet₂ : ∀ z ∈ segment ℝ leftPoint (leftCorner h) ∪
      segment ℝ (leftCorner h) (rightCorner h),
      z ∈ segment ℝ (rightCorner h) rightPoint → z = rightCorner h := by
    intro z hz hz'
    have hr := mem_segment_vert.mp hz'
    rcases hz with hz | hz
    · have hl := mem_segment_vert.mp hz
      have : (-1 : ℝ) = 1 := hl.1.symm.trans hr.1
      norm_num at this
    · have ht := mem_segment_horiz.mp hz
      ext i
      fin_cases i
      · exact hr.1
      · exact ht.1
  exact ((isArcBetween_segment hleft).concatenate (isArcBetween_segment htop) hmeet₁).concatenate
    (isArcBetween_segment hright) hmeet₂

lemma mem_threeSides (h : ℝ) (z : Plane) : z ∈ threeSides h ↔
    (z 0 = -1 ∧ z 1 ∈ Icc (min 0 h) (max 0 h)) ∨
    (z 1 = h ∧ z 0 ∈ Icc (-1) 1) ∨
    (z 0 = 1 ∧ z 1 ∈ Icc (min 0 h) (max 0 h)) := by
  simp only [threeSides, mem_union, mem_segment_vert, mem_segment_horiz,
    segment_eq_Icc', min_comm h 0, max_comm h 0]
  norm_num
  exact or_assoc

lemma square_mem_of_coords {z : Plane} (hx : -1 ≤ z 0 ∧ z 0 ≤ 1)
    (hy : -1 ≤ z 1 ∧ z 1 ≤ 1) : z ∈ Plane.closedSquare 0 1 := by
  change max |z 0 - 0| |z 1 - 0| ≤ 1
  simpa only [sub_zero] using max_le (abs_le.mpr hx) (abs_le.mpr hy)

lemma threeSides_one_subset_upper :
    threeSides 1 \ {leftPoint,rightPoint} ⊆ PlanarSquareSides.upperHalf := by
  rintro z ⟨hz,hzne⟩
  rw [mem_threeSides] at hz
  norm_num at hz
  rcases hz with ⟨hx,hy0,hy1⟩ | ⟨hy,hx0,hx1⟩ | ⟨hx,hy0,hy1⟩
  · have hyne : z 1 ≠ 0 := by
      intro he
      apply hzne
      have hzleft : z = leftPoint := by ext i; fin_cases i <;> assumption
      simp [hzleft]
    exact ⟨square_mem_of_coords (by rw [hx]; norm_num) ⟨by linarith,hy1⟩,
      lt_of_le_of_ne hy0 hyne.symm⟩
  · exact ⟨square_mem_of_coords ⟨hx0,hx1⟩ (by rw [hy]; norm_num), by change 0 < z 1; rw [hy]; norm_num⟩
  · have hyne : z 1 ≠ 0 := by
      intro he
      apply hzne
      have hzright : z = rightPoint := by ext i; fin_cases i <;> assumption
      simp [hzright]
    exact ⟨square_mem_of_coords (by rw [hx]; norm_num) ⟨by linarith,hy1⟩,
      lt_of_le_of_ne hy0 hyne.symm⟩

lemma threeSides_neg_one_subset_lower :
    threeSides (-1) \ {leftPoint,rightPoint} ⊆ PlanarSquareSides.lowerHalf := by
  rintro z ⟨hz,hzne⟩
  rw [mem_threeSides] at hz
  norm_num at hz
  rcases hz with ⟨hx,hy0,hy1⟩ | ⟨hy,hx0,hx1⟩ | ⟨hx,hy0,hy1⟩
  · have hyne : z 1 ≠ 0 := by
      intro he
      apply hzne
      have hzleft : z = leftPoint := by ext i; fin_cases i <;> assumption
      simp [hzleft]
    exact ⟨square_mem_of_coords (by rw [hx]; norm_num) ⟨hy0,by linarith⟩,
      lt_of_le_of_ne hy1 hyne⟩
  · exact ⟨square_mem_of_coords ⟨hx0,hx1⟩ (by rw [hy]; norm_num), by change z 1 < 0; rw [hy]; norm_num⟩
  · have hyne : z 1 ≠ 0 := by
      intro he
      apply hzne
      have hzright : z = rightPoint := by ext i; fin_cases i <;> assumption
      simp [hzright]
    exact ⟨square_mem_of_coords (by rw [hx]; norm_num) ⟨hy0,by linarith⟩,
      lt_of_le_of_ne hy1 hyne⟩

lemma left_mem_horizontal {l r : ℝ} (hl : l < -1) (hr : 1 < r) :
    leftPoint ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
  rw [PlanarHorizontalCrosscut.horizontal_segment l r (by linarith)]
  exact ⟨-1,⟨hl.le,by linarith⟩,rfl⟩

lemma right_mem_horizontal {l r : ℝ} (hl : l < -1) (hr : 1 < r) :
    rightPoint ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
  rw [PlanarHorizontalCrosscut.horizontal_segment l r (by linarith)]
  exact ⟨1,⟨by linarith,hr.le⟩,rfl⟩

/-- The square's upper and lower three-edge arcs give genuine second
crosscuts in the two Jordan sides of the outer horizontal cut. -/
theorem exists_two_second_crosscuts {C : Set Plane} {l r : ℝ}
    (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hsq : Plane.closedSquare 0 1 ⊆ inside C) :
    ∃ A₁ A₂, IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A₁ A₂ ∧
      IsCrosscut (A₁ ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
        (threeSides 1) leftPoint rightPoint ∧
      IsCrosscut (A₂ ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
        (threeSides (-1)) leftPoint rightPoint := by
  obtain ⟨A₁,A₂,hcut,hup,hlo⟩ := PlanarSquareSides.exists_labeled_square_sides hl hr h hsq
  refine ⟨A₁,A₂,hcut,?_,?_⟩
  · refine ⟨h.isJordanCurve_union hcut, isArcBetween_threeSides 1 (by norm_num),
      isPolygonal_threeSides 1, Or.inr (left_mem_horizontal hl hr),
      Or.inr (right_mem_horizontal hl hr), ?_⟩
    exact threeSides_one_subset_upper.trans hup
  · refine ⟨h.isJordanCurve_union hcut.symm, isArcBetween_threeSides (-1) (by norm_num),
      isPolygonal_threeSides (-1), Or.inr (left_mem_horizontal hl hr),
      Or.inr (right_mem_horizontal hl hr), ?_⟩
    exact threeSides_neg_one_subset_lower.trans hlo

end WP.Topology.PlanarSquareSecondCuts
