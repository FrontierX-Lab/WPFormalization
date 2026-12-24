import Papers.WP.Proof.Topology.PlanarRingCells

noncomputable section
open Metric Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc
open WP.Topology.PlanarCrosscutClosedCells WP.Topology.PlanarRingCells

namespace WP.Topology.PlanarRingCellIntersection

lemma connectors_subset_horizontal {l r : ℝ} (hl : l ≤ -1) (hr : 1 ≤ r) :
    leftConnector l ∪ rightConnector r ⊆ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
  rintro z (hz | hz)
  · rcases (mem_horizontal hl z).mp hz with ⟨hy,hlo,hhi⟩
    exact (mem_horizontal (show l ≤ r by linarith) z).mpr ⟨hy,hlo,by linarith⟩
  · rcases (mem_horizontal hr z).mp hz with ⟨hy,hlo,hhi⟩
    exact (mem_horizontal (show l ≤ r by linarith) z).mpr ⟨hy,by linarith,hhi⟩

lemma outerArc_inter_horizontal {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B) :
    outerArc A l r ∩ segment ℝ (Plane.mk l 0) (Plane.mk r 0) =
      leftConnector l ∪ rightConnector r := by
  apply Set.Subset.antisymm
  · rintro z ⟨(hzL | hzA) | hzR,hzP⟩
    · exact Or.inl hzL
    · have he : z ∈ ({Plane.mk l 0,Plane.mk r 0} : Set Plane) := by
        rw [← h.inter_eq]
        exact ⟨hzP,hcut.fst_subset hzA⟩
      rcases he with rfl | rfl
      · exact Or.inl (left_mem_segment ℝ _ _)
      · exact Or.inr (right_mem_segment ℝ _ _)
    · exact Or.inr hzR
  · intro z hz
    refine ⟨?_,connectors_subset_horizontal hl.le hr.le hz⟩
    rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz

lemma threeSides_inter_horizontal_subset_connectors {l r s : ℝ}
    (hl : l < -1) (hr : 1 < r) (hs : s ≠ 0) :
    threeSides s ∩ segment ℝ (Plane.mk l 0) (Plane.mk r 0) ⊆
      leftConnector l ∪ rightConnector r := by
  rintro z ⟨hzS,hzP⟩
  have hy := PlanarSquareSides.second_eq_zero_of_mem_segment (show l ≤ r by linarith) hzP
  rw [mem_threeSides] at hzS
  rcases hzS with ⟨hx,_⟩ | ⟨hy',_⟩ | ⟨hx,_⟩
  · have he : z = leftPoint := by ext i; fin_cases i <;> assumption
    rw [he]
    exact Or.inl (right_mem_segment ℝ _ _)
  · exact False.elim (hs (hy'.symm.trans hy))
  · have he : z = rightPoint := by ext i; fin_cases i <;> assumption
    rw [he]
    exact Or.inr (left_mem_segment ℝ _ _)

section Ring
variable {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B)
    (hu : IsCrosscut (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides 1) leftPoint rightPoint)
    (hd : IsCrosscut (B ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides (-1)) leftPoint rightPoint)
include hl hr h hcut hu

lemma upperCell_inter_horizontal :
    upperCell A l r ∩ segment ℝ (Plane.mk l 0) (Plane.mk r 0) =
      leftConnector l ∪ rightConnector r := by
  apply Set.Subset.antisymm
  · rintro z ⟨(hzQ | hzS) | hzIn,hzP⟩
    · exact outerArc_inter_horizontal hl hr h hcut ▸
        (show z ∈ outerArc A l r ∩ segment ℝ (Plane.mk l 0) (Plane.mk r 0) from ⟨hzQ,hzP⟩)
    · exact threeSides_inter_horizontal_subset_connectors hl hr (by norm_num : (1 : ℝ) ≠ 0)
        ⟨hzS,hzP⟩
    · have hzUp := (hu.side_subset (fun _ hC => jordan_curve_theorem hC)
        (cutPair_diameter_outerArc hl hr h hcut).symm hzIn).1
      exact False.elim ((h.side_subset (fun _ hC => jordan_curve_theorem hC) hcut hzUp).2 hzP)
  · intro z hz
    refine ⟨Or.inl (Or.inl ?_),connectors_subset_horizontal hl.le hr.le hz⟩
    rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz

include hd

/-- The two Jordan closed pieces of the annulus meet exactly along its two
radial connecting arcs. This is the gluing locus, including all four endpoints. -/
theorem cells_inter_exact_connectors :
    upperCell A l r ∩ lowerCell B l r = leftConnector l ∪ rightConnector r := by
  have hup := closed_side_partition_upper hl hr h hcut hu
  have hdn := closed_side_partition_lower hl hr h hcut hd
  have houter := closed_sides_inter h hcut
  apply Set.Subset.antisymm
  · rintro z ⟨hzup,hzdn⟩
    have hzP : z ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
      rw [← houter]
      exact ⟨hup.symm ▸ Or.inr hzup,hdn.symm ▸ Or.inr hzdn⟩
    exact upperCell_inter_horizontal hl hr h hcut hu ▸
      (show z ∈ upperCell A l r ∩ segment ℝ (Plane.mk l 0) (Plane.mk r 0) from ⟨hzup,hzP⟩)
  · rintro z (hzL | hzR)
    · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl hzL))),
        Or.inl (Or.inl (Or.inl (Or.inl hzL)))⟩
    · exact ⟨Or.inl (Or.inl (Or.inr hzR)),Or.inl (Or.inl (Or.inr hzR))⟩

end Ring

end WP.Topology.PlanarRingCellIntersection
