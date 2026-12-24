import Papers.WP.Proof.Topology.PlanarArcParameters

noncomputable section
open Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc
open WP.Topology.PlanarArcParameters

namespace WP.Topology.PlanarOuterArcParameters

lemma outerLeft_ne_inner {l : ℝ} (hl : l < -1) : Plane.mk l 0 ≠ leftPoint := by
  intro he
  exact hl.ne (congrArg (fun z : Plane => z 0) he)

lemma innerRight_ne_outer {r : ℝ} (hr : 1 < r) : rightPoint ≠ Plane.mk r 0 := by
  intro he
  exact hr.ne (congrArg (fun z : Plane => z 0) he)

def leftParameter (l : ℝ) (hl : l < -1) : ArcParameter (leftConnector l) leftPoint (Plane.mk l 0) :=
  ArcParameter.chosen (isArcBetween_segment (outerLeft_ne_inner hl)).reverse

def rightParameter (r : ℝ) (hr : 1 < r) : ArcParameter (rightConnector r) (Plane.mk r 0) rightPoint :=
  ArcParameter.chosen (isArcBetween_segment (innerRight_ne_outer hr)).reverse

def innerParameter (s : ℝ) (hs : s ≠ 0) : ArcParameter (threeSides s) rightPoint leftPoint :=
  ArcParameter.chosen (isArcBetween_threeSides s hs).reverse

section Outer
variable {C A B : Set Plane} {l r : ℝ} (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A B)
include hl hr h hcut

lemma left_meets_outer : ∀ z ∈ leftConnector l, z ∈ A → z = Plane.mk l 0 := by
  intro z hzL hzA
  have hzP := PlanarRingCellIntersection.connectors_subset_horizontal hl.le hr.le (Or.inl hzL)
  have he : z ∈ ({Plane.mk l 0,Plane.mk r 0} : Set Plane) := by
    rw [← h.inter_eq]
    exact ⟨hzP,hcut.fst_subset hzA⟩
  rcases he with he | he
  · exact he
  · have hz := (mem_horizontal hl.le z).mp hzL
    rw [he] at hz
    change _ ∧ _ ∧ r ≤ -1 at hz
    linarith [hz.2.2]

lemma left_outer_meets_right :
    ∀ z ∈ leftConnector l ∪ A, z ∈ rightConnector r → z = Plane.mk r 0 := by
  intro z hz hzR
  rcases hz with hzL | hzA
  · have hzL' := (mem_horizontal hl.le z).mp hzL
    have hzR' := (mem_horizontal hr.le z).mp hzR
    linarith [hzL'.2.2,hzR'.2.1]
  · have hzP := PlanarRingCellIntersection.connectors_subset_horizontal hl.le hr.le (Or.inr hzR)
    have he : z ∈ ({Plane.mk l 0,Plane.mk r 0} : Set Plane) := by
      rw [← h.inter_eq]
      exact ⟨hzP,hcut.fst_subset hzA⟩
    rcases he with he | he
    · have hz := (mem_horizontal hr.le z).mp hzR
      rw [he] at hz
      change _ ∧ 1 ≤ l ∧ _ at hz
      linarith [hz.2.1]
    · exact he

omit hl hr h hcut in
lemma quarter_mem {t : ℝ} (ht : t ∈ unitInterval) : t / 4 ∈ unitInterval :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

omit hl hr h hcut in
lemma half_mem {t : ℝ} (ht : t ∈ unitInterval) : t / 2 ∈ unitInterval :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

omit hl hr h hcut in
lemma shift_half_mem {t : ℝ} (ht : t ∈ unitInterval) : (t + 1) / 2 ∈ unitInterval :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

def outerParameter (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0)) :
    ArcParameter (outerArc A l r) leftPoint rightPoint :=
  ((leftParameter l hl).concat a (left_meets_outer hl hr h hcut)).concat
    (rightParameter r hr) (left_outer_meets_right hl hr h hcut)

lemma outerParameter_left (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    (outerParameter hl hr h hcut a).map (t / 4) = (leftParameter l hl).map t := by
  have he : t / 4 = (t / 2) / 2 := by ring
  rw [he,outerParameter]
  rw [ArcParameter.concat_left _ _ _ (half_mem ht),ArcParameter.concat_left _ _ _ ht]

lemma outerParameter_middle (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    (outerParameter hl hr h hcut a).map ((t + 1) / 4) = a.map t := by
  have he : (t + 1) / 4 = ((t + 1) / 2) / 2 := by ring
  rw [he,outerParameter]
  rw [ArcParameter.concat_left _ _ _ (shift_half_mem ht),ArcParameter.concat_right _ _ _ ht]

lemma outerParameter_right (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    (outerParameter hl hr h hcut a).map ((t + 1) / 2) = (rightParameter r hr).map t :=
  ArcParameter.concat_right _ _ _ ht

def cellLoop (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0)) : ℝ → Plane :=
  concatenate (outerParameter hl hr h hcut a).map (innerParameter s hs).map

lemma cellLoop_isLoop (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    (hsecond : IsCrosscut (A ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))
      (threeSides s) leftPoint rightPoint) : IsLoop (cellLoop hl hr h hcut s hs a) := by
  apply ArcParameter.loop_isLoop
  intro z hzQ hzS
  have hzC := (cutPair_diameter_outerArc hl hr h hcut).snd_subset hzQ
  have he : z ∈ ({leftPoint,rightPoint} : Set Plane) := by
    rw [← hsecond.inter_eq]
    exact ⟨hzS,hzC⟩
  exact he

lemma cellLoop_image (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0)) :
    cellLoop hl hr h hcut s hs a '' unitInterval = outerArc A l r ∪ threeSides s :=
  ArcParameter.loop_image _ _

lemma cellLoop_left (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    cellLoop hl hr h hcut s hs a (t / 8) = (leftParameter l hl).map t := by
  have he : t / 8 = (t / 4) / 2 := by ring
  rw [he,cellLoop,ArcParameter.loop_left _ _ (quarter_mem ht),outerParameter_left _ _ _ _ _ ht]

lemma cellLoop_middle (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    cellLoop hl hr h hcut s hs a ((t + 1) / 8) = a.map t := by
  have htm : (t + 1) / 4 ∈ unitInterval := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he : (t + 1) / 8 = ((t + 1) / 4) / 2 := by ring
  rw [he,cellLoop,ArcParameter.loop_left _ _ htm,outerParameter_middle _ _ _ _ _ ht]

lemma cellLoop_right (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    cellLoop hl hr h hcut s hs a ((t + 1) / 4) = (rightParameter r hr).map t := by
  have he : (t + 1) / 4 = ((t + 1) / 2) / 2 := by ring
  rw [he,cellLoop,ArcParameter.loop_left _ _ (shift_half_mem ht),outerParameter_right _ _ _ _ _ ht]

lemma cellLoop_inner (s : ℝ) (hs : s ≠ 0) (a : ArcParameter A (Plane.mk l 0) (Plane.mk r 0))
    {t : ℝ} (ht : t ∈ unitInterval) :
    cellLoop hl hr h hcut s hs a ((t + 1) / 2) = (innerParameter s hs).map t :=
  ArcParameter.loop_right _ _ ht

end Outer

end WP.Topology.PlanarOuterArcParameters
