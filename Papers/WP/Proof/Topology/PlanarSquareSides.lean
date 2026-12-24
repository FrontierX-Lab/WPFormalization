import Papers.WP.Proof.Topology.PlanarNestedSquareCrosscut

noncomputable section
open Metric Set Schoenflies

namespace WP.Topology.PlanarSquareSides

abbrev upperHalf : Set Plane := Plane.closedSquare 0 1 ∩ {z : Plane | 0 < z 1}
abbrev lowerHalf : Set Plane := Plane.closedSquare 0 1 ∩ {z : Plane | z 1 < 0}

lemma upperHalf_preconnected : IsPreconnected upperHalf :=
  ((Plane.convex_closedSquare 0 1).inter (Plane.convex_coord_gt 1 0)).isPreconnected

lemma lowerHalf_preconnected : IsPreconnected lowerHalf :=
  ((Plane.convex_closedSquare 0 1).inter (Plane.convex_coord_lt 1 0)).isPreconnected

lemma upper_point : Plane.mk 0 (1 / 2) ∈ upperHalf := by
  constructor
  · change max |0 - 0| |1 / 2 - 0| ≤ (1 : ℝ)
    norm_num
  · norm_num

lemma lower_point : Plane.mk 0 (-1 / 2) ∈ lowerHalf := by
  constructor
  · change max |0 - 0| |-1 / 2 - 0| ≤ (1 : ℝ)
    norm_num
  · norm_num

lemma second_eq_zero_of_mem_segment {l r : ℝ} (hlr : l ≤ r) {z : Plane}
    (hz : z ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) : z 1 = 0 := by
  rw [PlanarHorizontalCrosscut.horizontal_segment l r hlr] at hz
  obtain ⟨t,_,rfl⟩ := hz
  rfl

lemma axis_mem_segment {l r : ℝ} (hl : l ≤ -1) (hr : 1 ≤ r) {z : Plane}
    (hz : z ∈ Plane.closedSquare 0 1) (hz0 : z 1 = 0) :
    z ∈ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
  rw [PlanarHorizontalCrosscut.horizontal_segment l r (by linarith)]
  have hx : |z 0| ≤ 1 := by
    have hz' : max |z 0| |z 1| ≤ 1 := by
      simpa only [Plane.closedSquare, mem_ofPred_eq, Plane.supDist, Plane.supNorm,
        sub_zero] using hz
    have h := (le_max_left |z 0| |z 1|).trans hz'
    exact h
  refine ⟨z 0, ⟨hl.trans (abs_le.mp hx).1, (abs_le.mp hx).2.trans hr⟩, ?_⟩
  ext i
  fin_cases i <;> simp [hz0]

lemma upperHalf_subset_diff {C : Set Plane} {l r : ℝ} (hl : l ≤ -1) (hr : 1 ≤ r)
    (hsq : Plane.closedSquare 0 1 ⊆ inside C) :
    upperHalf ⊆ inside C \ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
  intro z hz
  refine ⟨hsq hz.1, fun hp => ?_⟩
  have he := second_eq_zero_of_mem_segment (show l ≤ r by linarith) hp
  exact (ne_of_gt hz.2) he

lemma lowerHalf_subset_diff {C : Set Plane} {l r : ℝ} (hl : l ≤ -1) (hr : 1 ≤ r)
    (hsq : Plane.closedSquare 0 1 ⊆ inside C) :
    lowerHalf ⊆ inside C \ segment ℝ (Plane.mk l 0) (Plane.mk r 0) := by
  intro z hz
  refine ⟨hsq hz.1, fun hp => ?_⟩
  have he := second_eq_zero_of_mem_segment (show l ≤ r by linarith) hp
  exact (ne_of_lt hz.2) he

lemma subset_side_of_preconnected {C P A₁ A₂ S : Set Plane} {p q x : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A₁ A₂)
    (hS : IsPreconnected S) (hsub : S ⊆ inside C \ P)
    (hx : x ∈ S) (hxside : x ∈ inside (A₁ ∪ P)) : S ⊆ inside (A₁ ∪ P) := by
  rw [← h.side_isComponent (fun _ hC => jordan_curve_theorem hC) hcut x hxside]
  exact hS.subset_connectedComponentIn hx hsub

lemma lower_in_other_side {C A₁ A₂ : Set Plane} {l r : ℝ}
    (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hcut : IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A₁ A₂)
    (hsq : Plane.closedSquare 0 1 ⊆ inside C)
    (hup : upperHalf ⊆ inside (A₁ ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0))) :
    lowerHalf ⊆ inside (A₂ ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) := by
  let P := segment ℝ (Plane.mk l 0) (Plane.mk r 0)
  have hlo := lowerHalf_subset_diff hl.le hr.le hsq
  have hsplit := h.inside_diff_eq (fun _ hC => jordan_curve_theorem hC) hcut h.hasArcCollars
  have hdnmem := hlo lower_point
  rw [hsplit] at hdnmem
  rcases hdnmem with hdn | hdn
  · have hlosub := subset_side_of_preconnected h hcut lowerHalf_preconnected hlo lower_point hdn
    have hzP : (0 : Plane) ∈ P := by
      apply axis_mem_segment hl.le hr.le
      · change max |0 - 0| |0 - 0| ≤ (1 : ℝ)
        norm_num
      · rfl
    have hzcl : (0 : Plane) ∈ closure (inside (A₂ ∪ P)) := by
      have hzfr : (0 : Plane) ∈ frontier (inside (A₂ ∪ P)) := by
        rw [h.frontier_side (fun _ hC => jordan_curve_theorem hC) hcut.symm]
        exact Or.inr hzP
      exact hzfr.1
    have hzopen : (0 : Plane) ∈ Plane.openSquare 0 1 := by
      change max |0 - 0| |0 - 0| < (1 : ℝ)
      norm_num
    obtain ⟨z,hzopen,hzside⟩ := mem_closure_iff.mp hzcl (Plane.openSquare 0 1)
      (Plane.isOpen_openSquare 0 1) hzopen
    have hzsq : z ∈ Plane.closedSquare 0 1 :=
      (show Plane.supDist z 0 < 1 from hzopen).le
    have hznz : z 1 ≠ 0 := by
      intro hz0
      exact (h.side_subset (fun _ hC => jordan_curve_theorem hC) hcut.symm hzside).2
        (axis_mem_segment hl.le hr.le hzsq hz0)
    have hzfirst : z ∈ inside (A₁ ∪ P) := by
      rcases lt_or_gt_of_ne hznz with hneg | hpos
      · exact hlosub ⟨hzsq,hneg⟩
      · exact hup ⟨hzsq,hpos⟩
    exact False.elim ((Set.disjoint_left.mp
      (h.disjoint_sides (fun _ hC => jordan_curve_theorem hC) hcut)) hzfirst hzside)
  · exact subset_side_of_preconnected h hcut.symm lowerHalf_preconnected hlo lower_point hdn

/-- Label the two Jordan sides of the horizontal crosscut by the actual upper
and lower halves of the contained square. Both include the square's boundary
edges away from the diameter, which is needed for the second cut. -/
theorem exists_labeled_square_sides {C : Set Plane} {l r : ℝ}
    (hl : l < -1) (hr : 1 < r)
    (h : IsCrosscut C (segment ℝ (Plane.mk l 0) (Plane.mk r 0)) (Plane.mk l 0) (Plane.mk r 0))
    (hsq : Plane.closedSquare 0 1 ⊆ inside C) :
    ∃ A₁ A₂, IsCutPair C (Plane.mk l 0) (Plane.mk r 0) A₁ A₂ ∧
      upperHalf ⊆ inside (A₁ ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) ∧
      lowerHalf ⊆ inside (A₂ ∪ segment ℝ (Plane.mk l 0) (Plane.mk r 0)) := by
  have hne : Plane.mk l 0 ≠ Plane.mk r 0 := by
    intro he
    have hc := congrArg (fun z : Plane => z 0) he
    change l = r at hc
    linarith
  obtain ⟨A₁,A₂,hcut⟩ := exists_isCutPair h.curve h.left_mem h.right_mem hne
  have hup := upperHalf_subset_diff hl.le hr.le hsq
  have hpmem := hup upper_point
  rw [h.inside_diff_eq (fun _ hC => jordan_curve_theorem hC) hcut h.hasArcCollars] at hpmem
  rcases hpmem with hpmem | hpmem
  · have hsub := subset_side_of_preconnected h hcut upperHalf_preconnected hup upper_point hpmem
    exact ⟨A₁,A₂,hcut,hsub,lower_in_other_side hl hr h hcut hsq hsub⟩
  · have hsub := subset_side_of_preconnected h hcut.symm upperHalf_preconnected hup upper_point hpmem
    exact ⟨A₂,A₁,hcut.symm,hsub,lower_in_other_side hl hr h hcut.symm hsq hsub⟩

end WP.Topology.PlanarSquareSides
