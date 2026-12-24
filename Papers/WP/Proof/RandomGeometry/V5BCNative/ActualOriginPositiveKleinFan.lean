import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullKleinFanGeometry

/-! The finite nearest-site polygon has its actual fan in ideal boundary order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- Two adjacent real ideal vertices of a contact face in the frame with its anchor at infinity. -/
def AdjacentKleinFanPair (E : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ E ∧ b ∈ E ∧ a < b ∧ ∀ x ∈ E, ¬ (a < x ∧ x < b)

private theorem finite_pair_brackets_of_mem_hull (E : Set ℝ) (z : ℍ)
    (hz : klein z ∈ convexHull ℝ (insert Complex.I (finiteKleinIdeal '' E)))
    (l t : ℝ) (hLo : ∀ x ∈ E, l ≤ x) (hHi : ∀ x ∈ E, x ≤ t) :
    l ≤ z.re ∧ z.re ≤ t := by
  have hLeft : 0 ≤ orient Complex.I (finiteKleinIdeal l) (klein z) := by
    apply convexHull_orient_nonneg _ _ _ ?_ _ hz
    rintro u (rfl | ⟨x,hx,rfl⟩)
    · simp
    · rw [orient_cyclic,orient_finiteIdeal_pair_infty]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hLo x hx))) (by positivity)
  have hRight : 0 ≤ orient (finiteKleinIdeal t) Complex.I (klein z) := by
    apply convexHull_orient_nonneg _ _ _ ?_ _ hz
    rintro u (rfl | ⟨x,hx,rfl⟩)
    · simp
    · rw [←orient_cyclic,orient_finiteIdeal_pair_infty]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hHi x hx))) (by positivity)
  rw [orient_infty_finiteIdeal] at hLeft
  rw [orient_reverse,orient_infty_finiteIdeal] at hRight
  have hD (a : ℝ) : 0 < (1 + a ^ 2) * kleinDenom z :=
    mul_pos (by positivity) (kleinDenom_pos z)
  have h₁ := (le_div_iff₀ (hD l)).mp hLeft
  have h₂ := (div_le_iff₀ (hD t)).mp (neg_nonneg.mp hRight)
  rw [zero_mul] at h₁ h₂
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem finite_real_contact_adjacent_bracket (E : Set ℝ) (hE : E.Finite)
    (l t : ℝ) (hl : l ∈ E) (ht : t ∈ E) (hlt : l < t)
    (x : ℝ) (hlx : l ≤ x) (hxt : x ≤ t) :
    ∃ a b : ℝ, AdjacentKleinFanPair E a b ∧ a ≤ x ∧ x ≤ b := by
  classical
  by_cases hX : x < t
  · let L := E ∩ Iic x
    let R := E ∩ Ioi x
    have hL : L.Finite := hE.subset inter_subset_left
    have hR : R.Finite := hE.subset inter_subset_left
    have hLne : hL.toFinset.Nonempty := ⟨l,hL.mem_toFinset.mpr ⟨hl,hlx⟩⟩
    have hRne : hR.toFinset.Nonempty := ⟨t,hR.mem_toFinset.mpr ⟨ht,hX⟩⟩
    let a := hL.toFinset.max' hLne
    let b := hR.toFinset.min' hRne
    have ha : a ∈ L := hL.mem_toFinset.mp (Finset.max'_mem _ _)
    have hb : b ∈ R := hR.mem_toFinset.mp (Finset.min'_mem _ _)
    refine ⟨a,b,⟨ha.1,hb.1,ha.2.trans_lt hb.2,?_⟩,ha.2,hb.2.le⟩
    intro u hu h
    by_cases hUx : u ≤ x
    · exact h.1.not_ge (Finset.le_max' _ _ (hL.mem_toFinset.mpr ⟨hu,hUx⟩))
    · exact h.2.not_ge (Finset.min'_le _ _ (hR.mem_toFinset.mpr ⟨hu,lt_of_not_ge hUx⟩))
  · have hEq : x = t := hxt.antisymm (le_of_not_gt hX)
    subst x
    let L := E ∩ Iio t
    have hL : L.Finite := hE.subset inter_subset_left
    have hLne : hL.toFinset.Nonempty := ⟨l,hL.mem_toFinset.mpr ⟨hl,hlt⟩⟩
    let a := hL.toFinset.max' hLne
    have ha : a ∈ L := hL.mem_toFinset.mp (Finset.max'_mem _ _)
    refine ⟨a,t,⟨ha.1,ht,ha.2,?_⟩,ha.2.le,le_rfl⟩
    intro u hu h
    exact h.1.not_ge (Finset.le_max' _ _ (hL.mem_toFinset.mpr ⟨hu,h.2⟩))

private theorem klein_fan_triangle_of_bracket (E : Set ℝ) (a b : ℝ)
    (hAdj : AdjacentKleinFanPair E a b) (z : ℍ)
    (hHull : klein z ∈ convexHull ℝ (insert Complex.I (finiteKleinIdeal '' E)))
    (haz : a ≤ z.re) (hzb : z.re ≤ b) :
    klein z ∈ convexHull ℝ ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ) := by
  have hab : a < b := hAdj.2.2.1
  have hPos : 0 < orient (finiteKleinIdeal a) (finiteKleinIdeal b) Complex.I := by
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  apply triangle_of_orient _ _ _ _ hPos
  · apply convexHull_orient_nonneg _ _ _ ?_ _ hHull
    rintro u (rfl | ⟨x,hx,rfl⟩)
    · exact hPos.le
    rw [orient_finiteIdeal_pair]
    apply div_nonneg _ (by positivity)
    have hOutside : x ≤ a ∨ b ≤ x := not_and_or.mp (hAdj.2.2.2 x hx) |>.imp
      le_of_not_gt le_of_not_gt
    have hProd : 0 ≤ (x - a) * (x - b) := by
      rcases hOutside with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (h.trans hab.le))
      · exact mul_nonneg (sub_nonneg.mpr (hab.le.trans h)) (sub_nonneg.mpr h)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) hProd]
  · rw [orient_reverse,orient_infty_finiteIdeal]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hzb))
      (mul_nonneg (by positivity) (kleinDenom_pos z).le))
  · rw [orient_infty_finiteIdeal]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr haz))
      (mul_nonneg (by positivity) (kleinDenom_pos z).le)

set_option maxHeartbeats 1950000 in
-- The normalized point and the actual finite interval extrema share exact Klein coordinates.
/-- A normalized finite ideal contact polygon with at least three vertices is covered by its
fan of genuine consecutive triangles, with the original anchor vertex at infinity. -/
theorem finite_ideal_contact_fan_cover (E : Set ℝ) (hE : E.Finite)
    (hTwo : ∃ l ∈ E, ∃ t ∈ E, l < t) (q : ℂ) (hq : ‖q‖ < 1)
    (hHull : q ∈ convexHull ℝ (insert Complex.I (finiteKleinIdeal '' E))) :
    ∃ a b : ℝ, AdjacentKleinFanPair E a b ∧
      q ∈ convexHull ℝ ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ) := by
  classical
  obtain ⟨l',hl',t',ht',h'⟩ := hTwo
  have hNe : hE.toFinset.Nonempty := ⟨l',hE.mem_toFinset.mpr hl'⟩
  let l := hE.toFinset.min' hNe
  let t := hE.toFinset.max' hNe
  have hl : l ∈ E := hE.mem_toFinset.mp (Finset.min'_mem _ _)
  have ht : t ∈ E := hE.mem_toFinset.mp (Finset.max'_mem _ _)
  have hLo (x : ℝ) (hx : x ∈ E) : l ≤ x := Finset.min'_le _ _ (hE.mem_toFinset.mpr hx)
  have hHi (x : ℝ) (hx : x ∈ E) : x ≤ t := Finset.le_max' _ _ (hE.mem_toFinset.mpr hx)
  have hlt : l < t := (hLo l' hl').trans_lt (h'.trans_le (hHi t' ht'))
  let z := kleinHomeomorph.symm ⟨q,by simpa using hq⟩
  have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  rw [←hz] at hHull ⊢
  obtain ⟨hlz,hzt⟩ := finite_pair_brackets_of_mem_hull E z hHull l t hLo hHi
  obtain ⟨a,b,hAdj,ha,hb⟩ := finite_real_contact_adjacent_bracket E hE l t hl ht hlt z.re hlz hzt
  exact ⟨a,b,hAdj,klein_fan_triangle_of_bracket E a b hAdj z hHull ha hb⟩

/-- Finite ideal boundary coordinates are distinct from the anchor at infinity. -/
theorem finiteKleinIdeal_ne_infty (x : ℝ) : finiteKleinIdeal x ≠ Complex.I := by
  intro h
  have hIm := congrArg Complex.im h
  change (x ^ 2 - 1) / (1 + x ^ 2) = 1 at hIm
  have hD : 0 < 1 + x ^ 2 := by positivity
  have he := (div_eq_iff hD.ne').mp hIm
  linarith

private theorem adjacent_pairs_ordered (E : Set ℝ) (a b c d : ℝ)
    (hab : AdjacentKleinFanPair E a b) (hcd : AdjacentKleinFanPair E c d)
    (hNe : a ≠ c ∨ b ≠ d) : b ≤ c ∨ d ≤ a := by
  rcases lt_trichotomy a c with h | h | h
  · exact Or.inl <| le_of_not_gt fun hc => hab.2.2.2 c hcd.1 ⟨h,hc⟩
  · subst c
    have hBD : b = d := by
      apply le_antisymm
      · exact le_of_not_gt fun hd => hab.2.2.2 d hcd.2.1 ⟨hcd.2.2.1,hd⟩
      · exact le_of_not_gt fun hb => hcd.2.2.2 b hab.2.1 ⟨hab.2.2.1,hb⟩
    exact (hNe.elim (fun he => he rfl) (fun he => he hBD)).elim
  · exact Or.inr <| le_of_not_gt fun ha => hcd.2.2.2 a hab.1 ⟨h,ha⟩

private theorem klein_fan_triangles_disjoint_of_order (a b c d : ℝ)
    (hab : a < b) (hcd : c < d) (hOrder : b ≤ c) :
    Disjoint (interior (convexHull ℝ ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ)))
      (interior (convexHull ℝ ({finiteKleinIdeal c,finiteKleinIdeal d,Complex.I} : Set ℂ))) := by
  have hLeft : convexHull ℝ ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ) ⊆
      {z : ℂ | 0 ≤ orient (finiteKleinIdeal b) Complex.I z} := by
    apply convexHull_orient_nonneg
    intro z hz
    rcases hz with rfl | rfl | rfl
    · rw [←orient_cyclic,orient_finiteIdeal_pair_infty]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le)) (by positivity)
    · simp
    · simp
  have hRight : convexHull ℝ ({finiteKleinIdeal c,finiteKleinIdeal d,Complex.I} : Set ℂ) ⊆
      {z : ℂ | 0 ≤ orient Complex.I (finiteKleinIdeal b) z} := by
    apply convexHull_orient_nonneg
    have hVertex (x : ℝ) (hx : b ≤ x) :
        0 ≤ orient Complex.I (finiteKleinIdeal b) (finiteKleinIdeal x) := by
      rw [orient_cyclic,orient_finiteIdeal_pair_infty]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (by positivity)
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hVertex c hOrder
    · exact hVertex d (hOrder.trans hcd.le)
    · simp
  apply disjoint_left.mpr
  intro z hzL hzR
  have hL := interior_orient_pos _ _ _ (finiteKleinIdeal_ne_infty b) (interior_mono hLeft hzL)
  have hR := interior_orient_pos _ _ _ (finiteKleinIdeal_ne_infty b).symm (interior_mono hRight hzR)
  rw [orient_reverse] at hL
  linarith

/-- Distinct genuine consecutive triangles of the normalized ideal fan have disjoint interiors. -/
theorem finite_ideal_contact_fan_interiors_disjoint (E : Set ℝ) (a b c d : ℝ)
    (hab : AdjacentKleinFanPair E a b) (hcd : AdjacentKleinFanPair E c d)
    (hNe : a ≠ c ∨ b ≠ d) :
    Disjoint (interior (convexHull ℝ ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ)))
      (interior (convexHull ℝ ({finiteKleinIdeal c,finiteKleinIdeal d,Complex.I} : Set ℂ))) := by
  rcases adjacent_pairs_ordered E a b c d hab hcd hNe with h | h
  · exact klein_fan_triangles_disjoint_of_order a b c d hab.2.2.1 hcd.2.2.1 h
  · exact (klein_fan_triangles_disjoint_of_order c d a b hcd.2.2.1 hab.2.2.1 h).symm

end WP.V5.Brownian.BC
