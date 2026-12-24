import Papers.WP.Proof.Local.RecordedRerootGrid

/-! Between successive physical grid corners the finite height changes
by at most one vertical increment. The same estimate works at time one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

private theorem before_grid (D : ℕ) (hD : 0 < D) (s : I) :
    ∃ i : Fin D, |(D : ℝ) * (s : ℝ) - i.val| ≤ 1 := by
  let x := (D : ℝ) * (s : ℝ)
  have hx : 0 ≤ x := mul_nonneg (by positivity) s.property.1
  have hx' : x ≤ D := by
    simpa [x] using mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg D)
  rcases hx'.lt_or_eq with h | h
  · have hlo := Nat.floor_le hx
    refine ⟨⟨⌊x⌋₊,Nat.cast_lt.mp (hlo.trans_lt h)⟩,?_⟩
    change |x - (⌊x⌋₊ : ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith [Nat.lt_floor_add_one x]
  · refine ⟨⟨D - 1,by omega⟩,?_⟩
    change |x - ((D - 1 : ℕ) : ℝ)| ≤ 1
    rw [h,Nat.cast_sub hD,Nat.cast_one]
    simp

theorem near_start_grid (t : FiniteTree) (s : I) :
    ∃ i : PhysicalContourRank t, dist s (contourGridPhase i) ≤
        ((finiteContourEdgeVisits t).length : ℝ)⁻¹ ∧
      dist (finiteNormalizedContourHeight t s)
        (finiteNormalizedContourHeight t (contourGridPhase i)) ≤
        (Real.sqrt ((t.1.numLeaves : ℝ) + 1))⁻¹ := by
  let D := (finiteContourEdgeVisits t).length
  have hD : 0 < D := by
    rw [show D = _ from finiteContourEdgeVisits_length t]
    have := t.1.numLeaves_pos
    omega
  obtain ⟨i,hi⟩ := before_grid D hD s
  let b := contourGridPhase i
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : (D : ℝ) * (b : ℝ) = i.val := by
    change (D : ℝ) * (i.val / (D : ℝ)) = _
    field_simp
  rw [← hb] at hi
  refine ⟨i,?_,?_⟩
  · change |(s : ℝ) - (b : ℝ)| ≤ (D : ℝ)⁻¹
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_inv_cancel₀ hd.ne',← abs_of_pos hd,← abs_mul,mul_sub]
    exact hi
  · let T := decode t.1 t.2
    let a := (Real.sqrt ((t.1.numLeaves : ℝ) + 1))⁻¹
    have ha : 0 ≤ a := by unfold a; positivity
    have hu (z : I) : (D : ℝ) * (z : ℝ) ∈ Icc (0 : ℝ) D :=
      ⟨mul_nonneg hd.le z.property.1,by simpa using mul_le_mul_of_nonneg_left z.property.2 hd.le⟩
    have hl := (contourHeightAt_lipschitzOnWith T).dist_le_mul _ (hu s) _ (hu b)
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hl
    change |a * contourHeightAt T (D * (s : ℝ)) - a * contourHeightAt T (D * (b : ℝ))| ≤ a
    rw [← mul_sub,abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (hl.trans hi)

theorem angular_height_graph (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (s : I) :
    ∃ u : I, dist s u ≤ ((finiteContourEdgeVisits t).length : ℝ)⁻¹ ∧
      dist (finiteNormalizedContourHeight (physicalLeafReroot t k) s)
        (physicalReroot (contourGridPhase r) (finiteNormalizedContourHeight t) u) ≤
          (Real.sqrt ((t.1.numLeaves : ℝ) + 1))⁻¹ := by
  obtain ⟨i,hi,hv⟩ := near_start_grid (physicalLeafReroot t k) s
  refine ⟨contourGridPhase i,?_,?_⟩
  · exact hi.trans_eq (congrArg (fun m : ℕ => (m : ℝ)⁻¹) (physicalLeafReroot_duration t k).symm)
  · rw [← reroot_grid t k r hr i]
    change _ ≤ (Real.sqrt (((afterLeafSuccessors t.1 k).numLeaves : ℝ) + 1))⁻¹ at hv
    rwa [afterLeafSuccessors_numLeaves] at hv

end WP.V5.Brownian.BC.SelectedChildJoint
