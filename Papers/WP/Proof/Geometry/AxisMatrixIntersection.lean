import Papers.WP.Proof.Geometry.CollarEndpointMatrix

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

theorem smul_axis_re (A : SL(2, ℝ)) (t : ℝ) :
    (A • axis t).re =
      (A 0 0 * A 1 0 * Real.exp t ^ 2 + A 0 1 * A 1 1) /
        ((A 1 0) ^ 2 * Real.exp t ^ 2 + (A 1 1) ^ 2) := by
  change (↑(A • axis t) : ℂ).re = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [axis, Complex.div_re, Complex.normSq_apply]
  ring

theorem smul_axis_im (A : SL(2, ℝ)) (t : ℝ) :
    (A • axis t).im = Real.exp t /
      ((A 1 0) ^ 2 * Real.exp t ^ 2 + (A 1 1) ^ 2) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  change (↑(A • axis t) : ℂ).im = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [axis, Complex.div_im, Complex.normSq_apply]
  linear_combination (Real.exp t /
    ((A 1 0) ^ 2 * Real.exp t ^ 2 + (A 1 1) ^ 2)) * hd

theorem smul_axis_re_div_im (A : SL(2, ℝ)) (t : ℝ) :
    (A • axis t).re / (A • axis t).im =
      A 0 0 * A 1 0 * Real.exp t + A 0 1 * A 1 1 / Real.exp t := by
  have hd : (A 1 0) ^ 2 * Real.exp t ^ 2 + (A 1 1) ^ 2 ≠ 0 := by
    intro h
    have hi := (A • axis t).im_pos
    rw [smul_axis_im, h, div_zero] at hi
    exact lt_irrefl 0 hi
  rw [smul_axis_re, smul_axis_im]
  field_simp [hd, Real.exp_ne_zero]

theorem mem_range_axis_iff (z : ℍ) : z ∈ range axis ↔ z.re = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro h
    refine ⟨Real.log z.im, ?_⟩
    apply UpperHalfPlane.ext_re_im
    · simpa using h.symm
    · simpa using Real.exp_log z.im_pos

/-- Opposite signs of the two real numerator coefficients explicitly
produce an intersection with the vertical geodesic. -/
theorem axis_intersection_of_coefficient_product_neg (A : SL(2, ℝ))
    (h : (A 0 0 * A 1 0) * (A 0 1 * A 1 1) < 0) :
    (range axis ∩ range (conjugateAxis A)).Nonempty := by
  let p := A 0 0 * A 1 0
  let q := A 0 1 * A 1 1
  have hp : p ≠ 0 := by intro hp; change p * q < 0 at h; simp [hp] at h
  have hr : 0 < -q / p := by
    rcases lt_or_gt_of_ne hp with hp | hp
    · exact div_pos_of_neg_of_neg (by change p * q < 0 at h; nlinarith) hp
    · exact div_pos (by change p * q < 0 at h; nlinarith) hp
  let t := Real.log (Real.sqrt (-q / p))
  have het : Real.exp t ^ 2 = -q / p := by
    dsimp [t]
    rw [Real.exp_log (Real.sqrt_pos.mpr hr), Real.sq_sqrt hr.le]
  refine ⟨A • axis t, ?_, ⟨t, rfl⟩⟩
  rw [mem_range_axis_iff, smul_axis_re, het]
  have hn : A 0 0 * A 1 0 * (-q / p) + A 0 1 * A 1 1 = 0 := by
    change p * (-q / p) + q = 0
    field_simp
    ring
  rw [hn, zero_div]

theorem coefficient_product_nonneg_of_disjoint_axes (A : SL(2, ℝ))
    (h : Disjoint (range axis) (range (conjugateAxis A))) :
    0 ≤ (A 0 0 * A 1 0) * (A 0 1 * A 1 1) := by
  by_contra hn
  have hi := axis_intersection_of_coefficient_product_neg A (lt_of_not_ge hn)
  exact hi.ne_empty (Set.disjoint_iff_inter_eq_empty.mp h)

theorem disjoint_axes_of_coefficient_product_pos (A : SL(2, ℝ))
    (h : 0 < (A 0 0 * A 1 0) * (A 0 1 * A 1 1)) :
    Disjoint (range axis) (range (conjugateAxis A)) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨t, rfl⟩
  have hr : (A • axis t).re = 0 := (mem_range_axis_iff _).mp hz
  have ht : A 0 0 * A 1 0 * Real.exp t + A 0 1 * A 1 1 / Real.exp t = 0 := by
    rw [← smul_axis_re_div_im, hr, zero_div]
  have hn : A 0 0 * A 1 0 * Real.exp t ^ 2 + A 0 1 * A 1 1 = 0 := by
    have hm := congrArg (fun x : ℝ => x * Real.exp t) ht
    simpa only [add_mul, div_mul_cancel₀ _ (Real.exp_ne_zero _), zero_mul,
      pow_two, mul_assoc] using hm
  have hm := congrArg (fun x : ℝ => x * (A 0 0 * A 1 0)) hn
  nlinarith only [hm, h, sq_nonneg (A 0 0 * A 1 0 * Real.exp t)]

theorem bottom_right_nonpos_of_disjoint_axes (A : SL(2, ℝ))
    (h : Disjoint (range axis) (range (conjugateAxis A)))
    (hs : (A 0 0 * A 1 0) * A 0 1 < 0) : A 1 1 ≤ 0 := by
  have hn := coefficient_product_nonneg_of_disjoint_axes A h
  by_contra hd
  have hp := mul_neg_of_neg_of_pos hs (lt_of_not_ge hd)
  nlinarith only [hn, hp]

theorem disjoint_conjugated_axes (P A : SL(2, ℝ))
    (h : Disjoint (range (conjugateAxis P)) (range (conjugateAxis (A * P)))) :
    Disjoint (range axis) (range (conjugateAxis (P⁻¹ * A * P))) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have he : conjugateAxis P s = conjugateAxis (A * P) t := by
    change P • axis s = (A * P) • axis t
    rw [hs, ← ht]
    simp [conjugateAxis, mul_smul]
  exact Set.disjoint_left.mp h (mem_range_self s) ⟨t, he.symm⟩

theorem disjoint_axes_of_disjoint_conjugated_axes (P A : SL(2, ℝ))
    (h : Disjoint (range axis) (range (conjugateAxis (P⁻¹ * A * P)))) :
    Disjoint (range (conjugateAxis P)) (range (conjugateAxis (A * P))) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have he : axis s = conjugateAxis (P⁻¹ * A * P) t := by
    have he := congrArg (fun z : ℍ => P⁻¹ • z) (hs.trans ht.symm)
    simpa [conjugateAxis, mul_smul] using he
  exact Set.disjoint_left.mp h (mem_range_self s) ⟨t, he.symm⟩

end WP.Geometry.HyperbolicCollar
