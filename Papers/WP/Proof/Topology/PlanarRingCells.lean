import Papers.WP.Proof.Topology.PlanarCrosscutClosedCells

noncomputable section
open Metric Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc
open WP.Topology.PlanarCrosscutClosedCells WP.Topology.PlanarHalfRectangle

namespace WP.Topology.PlanarRingCells

abbrev upperRectangle : Set Plane := closedRegion (diameter ∪ threeSides 1)
abbrev lowerRectangle : Set Plane := closedRegion (diameter ∪ threeSides (-1))
abbrev upperCell (A : Set Plane) (l r : ℝ) : Set Plane :=
  closedRegion (outerArc A l r ∪ threeSides 1)
abbrev lowerCell (A : Set Plane) (l r : ℝ) : Set Plane :=
  closedRegion (outerArc A l r ∪ threeSides (-1))

lemma rectangle_union_square : upperRectangle ∪ lowerRectangle = Plane.closedSquare 0 1 := by
  dsimp only [upperRectangle,lowerRectangle,closedRegion]
  rw [closed_upper_rectangle,closed_lower_rectangle,Plane.closedSquare_eq_inter]
  ext z
  simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
  norm_num
  constructor
  · rintro (⟨hx0,hx1,hy0,hy1⟩ | ⟨hx0,hx1,hy0,hy1⟩)
    all_goals exact ⟨⟨hx0,hx1⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    by_cases hy : 0 ≤ z 1
    · exact Or.inl ⟨hx0,hx1,hy,hy1⟩
    · exact Or.inr ⟨hx0,hx1,hy0,by linarith⟩

lemma rectangle_inter_horizontal_subset_diameter {l r : ℝ} (hlr : l ≤ r) :
    (upperRectangle ∪ lowerRectangle) ∩ segment ℝ (Plane.mk l 0) (Plane.mk r 0) ⊆ diameter := by
  rw [rectangle_union_square]
  rintro z ⟨hzsq,hzP⟩
  have hy := PlanarSquareSides.second_eq_zero_of_mem_segment hlr hzP
  exact PlanarSquareSides.axis_mem_segment (by norm_num) (by norm_num) hzsq hy

lemma threeSides_union_modelCurve : threeSides 1 ∪ threeSides (-1) = modelCurve := by
  ext z
  simp only [mem_union,mem_threeSides,modelCurve_eq_sides,mem_sideTop,mem_sideLeft,
    mem_sideBottom,mem_sideRight,abs_le]
  norm_num
  grind

lemma threeSides_one_subset_square : threeSides 1 ⊆ Plane.closedSquare 0 1 := by
  rw [← rectangle_union_square]
  intro z hz
  exact Or.inl (Or.inl (Or.inr hz))

lemma threeSides_neg_one_subset_square : threeSides (-1) ⊆ Plane.closedSquare 0 1 := by
  rw [← rectangle_union_square]
  intro z hz
  exact Or.inr (Or.inl (Or.inr hz))

lemma square_diff_open : Plane.closedSquare 0 1 \ Plane.openSquare 0 1 = modelCurve := by
  rw [← modelCurve_union_inside, ← inside_modelCurve]
  ext z
  constructor
  · rintro ⟨hz,hznot⟩
    exact hz.resolve_right hznot
  · intro hz
    exact ⟨Or.inl hz,fun hi => inside_subset_compl hi hz⟩

lemma closed_side_partition_upper {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B)
    (hu : IsCrosscut (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides 1) leftPoint rightPoint) :
    closedRegion (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) =
      upperRectangle ∪ upperCell A l r :=
  closed_partition hu (cutPair_diameter_outerArc hl hr h hcut)

lemma closed_side_partition_lower {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B)
    (hd : IsCrosscut (B ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides (-1)) leftPoint rightPoint) :
    closedRegion (B ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) =
      lowerRectangle ∪ lowerCell B l r :=
  closed_partition hd (cutPair_diameter_outerArc hl hr h hcut.symm)


section Ring
variable {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B)
    (hu : IsCrosscut (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides 1) leftPoint rightPoint)
    (hd : IsCrosscut (B ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides (-1)) leftPoint rightPoint)

include hl hr h hcut hu hd

lemma upperCell_inter_square : upperCell A l r ∩ Plane.closedSquare 0 1 = threeSides 1 := by
  have hup := closed_side_partition_upper hl hr h hcut hu
  have hdn := closed_side_partition_lower hl hr h hcut hd
  have hinner := closed_sides_inter hu (cutPair_diameter_outerArc hl hr h hcut)
  have houter := closed_sides_inter h hcut
  apply Set.Subset.antisymm
  · rintro z ⟨hzcell,hzsq⟩
    rw [← rectangle_union_square] at hzsq
    rcases hzsq with hzup | hzdn
    · exact hinner ▸ (show z ∈ upperRectangle ∩ upperCell A l r from ⟨hzup,hzcell⟩)
    · have hzP : z ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
        rw [← houter]
        exact ⟨hup.symm ▸ Or.inr hzcell,hdn.symm ▸ Or.inl hzdn⟩
      have hzI := rectangle_inter_horizontal_subset_diameter (show l ≤ r by linarith)
        ⟨Or.inr hzdn,hzP⟩
      exact hinner ▸ (show z ∈ upperRectangle ∩ upperCell A l r from
        ⟨Or.inl (Or.inl hzI),hzcell⟩)
  · intro z hz
    exact ⟨Or.inl (Or.inr hz),threeSides_one_subset_square hz⟩

lemma lowerCell_inter_square : lowerCell B l r ∩ Plane.closedSquare 0 1 = threeSides (-1) := by
  have hup := closed_side_partition_upper hl hr h hcut hu
  have hdn := closed_side_partition_lower hl hr h hcut hd
  have hinner := closed_sides_inter hd (cutPair_diameter_outerArc hl hr h hcut.symm)
  have houter := closed_sides_inter h hcut
  apply Set.Subset.antisymm
  · rintro z ⟨hzcell,hzsq⟩
    rw [← rectangle_union_square] at hzsq
    rcases hzsq with hzup | hzdn
    · have hzP : z ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
        rw [← houter]
        exact ⟨hup.symm ▸ Or.inl hzup,hdn.symm ▸ Or.inr hzcell⟩
      have hzI := rectangle_inter_horizontal_subset_diameter (show l ≤ r by linarith)
        ⟨Or.inl hzup,hzP⟩
      exact hinner ▸ (show z ∈ lowerRectangle ∩ lowerCell B l r from
        ⟨Or.inl (Or.inl hzI),hzcell⟩)
    · exact hinner ▸ (show z ∈ lowerRectangle ∩ lowerCell B l r from ⟨hzdn,hzcell⟩)
  · intro z hz
    exact ⟨Or.inl (Or.inr hz),threeSides_neg_one_subset_square hz⟩

lemma closed_outer_eq_square_union_cells :
    closedRegion C = Plane.closedSquare 0 1 ∪ (upperCell A l r ∪ lowerCell B l r) := by
  rw [closed_partition h hcut, closed_side_partition_upper hl hr h hcut hu,
    closed_side_partition_lower hl hr h hcut hd, ← rectangle_union_square]
  ext z
  simp only [mem_union]
  tauto

lemma cells_inter_square :
    (upperCell A l r ∪ lowerCell B l r) ∩ Plane.closedSquare 0 1 = modelCurve := by
  rw [Set.union_inter_distrib_right, upperCell_inter_square hl hr h hcut hu hd,
    lowerCell_inter_square hl hr h hcut hu hd, threeSides_union_modelCurve]

/-- Exact set-level annulus decomposition into the two constructed Jordan
closed regions. This is still before the parameterized gluing step. -/
theorem cells_union_exact_annulus :
    upperCell A l r ∪ lowerCell B l r = closedRegion C \ Plane.openSquare 0 1 := by
  have hout := closed_outer_eq_square_union_cells hl hr h hcut hu hd
  have hint := cells_inter_square hl hr h hcut hu hd
  ext z
  constructor
  · intro hz
    refine ⟨hout.symm ▸ Or.inr hz, ?_⟩
    intro hzopen
    have hzsq : z ∈ Plane.closedSquare 0 1 := (show Plane.supDist z 0 < 1 from hzopen).le
    have hzbd : z ∈ modelCurve := hint ▸ (show z ∈
      (upperCell A l r ∪ lowerCell B l r) ∩ Plane.closedSquare 0 1 from ⟨hz,hzsq⟩)
    have hznot : z ∈ Plane.closedSquare 0 1 \ Plane.openSquare 0 1 := square_diff_open.symm ▸ hzbd
    exact hznot.2 hzopen
  · rintro ⟨hzout,hznot⟩
    rw [hout] at hzout
    rcases hzout with hzsq | hzcell
    · have hzbd : z ∈ modelCurve := square_diff_open ▸
        (show z ∈ Plane.closedSquare 0 1 \ Plane.openSquare 0 1 from ⟨hzsq,hznot⟩)
      exact (show z ∈ (upperCell A l r ∪ lowerCell B l r) ∩ Plane.closedSquare 0 1 from
        hint.symm ▸ hzbd).1
    · exact hzcell

end Ring

end WP.Topology.PlanarRingCells
