import Papers.WP.Proof.Topology.PlanarSquareSecondCuts

noncomputable section
open Metric Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts

namespace WP.Topology.PlanarSquareOuterArc

abbrev diameter : Set Plane := segment ℝ leftPoint rightPoint
abbrev leftConnector (l : ℝ) : Set Plane := segment ℝ (Plane.mk l 0) leftPoint
abbrev rightConnector (r : ℝ) : Set Plane := segment ℝ rightPoint (Plane.mk r 0)
def outerArc (A : Set Plane) (l r : ℝ) : Set Plane := (leftConnector l ∪ A) ∪ rightConnector r

lemma mem_horizontal {a b : ℝ} (hab : a ≤ b) (z : Plane) :
    z ∈ segment ℝ (Plane.mk a 0) (Plane.mk b 0) ↔ z 1 = 0 ∧ a ≤ z 0 ∧ z 0 ≤ b := by
  rw [mem_segment_horiz, segment_eq_Icc hab]
  rfl

lemma horizontal_partition {l r : ℝ} (hl : l ≤ -1) (hr : 1 ≤ r) :
    segment ℝ (Plane.mk l 0) (Plane.mk r 0) =
      leftConnector l ∪ diameter ∪ rightConnector r := by
  ext z
  simp only [mem_union, mem_horizontal (show l ≤ r by linarith),
    mem_horizontal hl, mem_horizontal (show (-1 : ℝ) ≤ 1 by norm_num), mem_horizontal hr]
  constructor
  · rintro ⟨hy,hlo,hhi⟩
    by_cases hz : z 0 ≤ -1
    · exact Or.inl (Or.inl ⟨hy,hlo,hz⟩)
    by_cases hz' : z 0 ≤ 1
    · exact Or.inl (Or.inr ⟨hy,by linarith,hz'⟩)
    · exact Or.inr ⟨hy,by linarith,hhi⟩
  · rintro ((⟨hy,hlo,hhi⟩ | ⟨hy,hlo,hhi⟩) | ⟨hy,hlo,hhi⟩)
    · exact ⟨hy,hlo,by linarith⟩
    · exact ⟨hy,by linarith,by linarith⟩
    · exact ⟨hy,by linarith,hhi⟩

lemma isArcBetween_outerArc {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B) :
    IsArcBetween (outerArc A l r) leftPoint rightPoint := by
  have hneL : Plane.mk l 0 ≠ leftPoint := by
    intro he
    exact hl.ne (congrArg (fun z : Plane => z 0) he)
  have hneR : rightPoint ≠ Plane.mk r 0 := by
    intro he
    exact hr.ne (congrArg (fun z : Plane => z 0) he)
  have hLP : leftConnector l ⊆ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
    intro z hz
    rcases (mem_horizontal hl.le z).mp hz with ⟨hy,hlo,hhi⟩
    exact (mem_horizontal (show l ≤ r by linarith) z).mpr ⟨hy,hlo,by linarith⟩
  have hRP : rightConnector r ⊆ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
    intro z hz
    rcases (mem_horizontal hr.le z).mp hz with ⟨hy,hlo,hhi⟩
    exact (mem_horizontal (show l ≤ r by linarith) z).mpr ⟨hy,by linarith,hhi⟩
  have hmeetL : ∀ z ∈ leftConnector l, z ∈ A → z = Plane.mk l 0 := by
    intro z hzL hzA
    have he : z ∈ ({Plane.mk l 0,Plane.mk r 0} : Set Plane) :=
by
      rw [← h.inter_eq]
      exact ⟨hLP hzL,hcut.fst_subset hzA⟩
    rcases he with he | he
    · exact he
    · have hz := (mem_horizontal hl.le z).mp hzL
      rw [he] at hz
      change _ ∧ _ ∧ r ≤ -1 at hz
      linarith [hz.2.2]
  have hmeetR : ∀ z ∈ leftConnector l ∪ A, z ∈ rightConnector r → z = Plane.mk r 0 := by
    intro z hz hzR
    rcases hz with hzL | hzA
    · have hzl := (mem_horizontal hl.le z).mp hzL
      have hzr := (mem_horizontal hr.le z).mp hzR
      linarith [hzl.2.2,hzr.2.1]
    · have he : z ∈ ({Plane.mk l 0,Plane.mk r 0} : Set Plane) :=
by
        rw [← h.inter_eq]
        exact ⟨hRP hzR,hcut.fst_subset hzA⟩
      rcases he with he | he
      · have hz := (mem_horizontal hr.le z).mp hzR
        rw [he] at hz
        change _ ∧ 1 ≤ l ∧ _ at hz
        linarith [hz.2.1]
      · exact he
  exact ((isArcBetween_segment hneL).reverse.concatenate hcut.fst hmeetL).concatenate
    (isArcBetween_segment hneR).reverse hmeetR

lemma outerArc_inter_diameter {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B) :
    outerArc A l r ∩ diameter = {leftPoint,rightPoint} := by
  apply Set.Subset.antisymm
  · rintro z ⟨(hzL | hzA) | hzR,hzI⟩
    all_goals have hzi := (mem_horizontal (show (-1 : ℝ) ≤ 1 by norm_num) z).mp hzI
    · have hzl := (mem_horizontal hl.le z).mp hzL
      have hx : z 0 = -1 := by linarith [hzi.2.1,hzl.2.2]
      have he : z = leftPoint := by
        ext i
        fin_cases i
        · exact hx
        · exact hzi.1
      exact Or.inl he
    · have hzP : z ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) :=
        (mem_horizontal (show l ≤ r by linarith) z).mpr
          ⟨hzi.1,by linarith [hzi.2.1],by linarith [hzi.2.2]⟩
      have he : z ∈ ({Plane.mk l 0,Plane.mk r 0} : Set Plane) := by
        rw [← h.inter_eq]
        exact ⟨hzP,hcut.fst_subset hzA⟩
      rcases he with he | he
      · rw [he] at hzi
        change _ ∧ -1 ≤ l ∧ _ at hzi
        linarith [hzi.2.1]
      · rw [he] at hzi
        change _ ∧ _ ∧ r ≤ 1 at hzi
        linarith [hzi.2.2]
    · have hzr := (mem_horizontal hr.le z).mp hzR
      have hx : z 0 = 1 := by linarith [hzi.2.2,hzr.2.1]
      have he : z = rightPoint := by
        ext i
        fin_cases i
        · exact hx
        · exact hzi.1
      exact Or.inr he
  · rintro z (rfl | rfl)
    · exact ⟨Or.inl (Or.inl (right_mem_segment ℝ _ _)),left_mem_segment ℝ _ _⟩
    · exact ⟨Or.inr (left_mem_segment ℝ _ _),right_mem_segment ℝ _ _⟩

/-- The two prescribed arcs of the side boundary: its middle diameter and
its outer detour. This fixes the exact cut pair for the second crosscut. -/
theorem cutPair_diameter_outerArc {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B) :
    IsCutPair (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      leftPoint rightPoint diameter (outerArc A l r) := by
  have hne : leftPoint ≠ rightPoint := by
    intro he
    have he' := congrArg (fun z : Plane => z 0) he
    norm_num at he'
  refine ⟨isArcBetween_segment hne, isArcBetween_outerArc hl hr h hcut, ?_, ?_⟩
  · rw [horizontal_partition hl.le hr.le]
    ext z
    simp only [outerArc, mem_union]
    tauto
  · rw [Set.inter_comm, outerArc_inter_diameter hl hr h hcut]

end WP.Topology.PlanarSquareOuterArc
