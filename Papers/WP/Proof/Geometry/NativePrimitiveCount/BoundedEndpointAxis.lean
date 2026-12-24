import Papers.WP.Proof.Geometry.SemiIdealGeodesics

/-! A uniform compact region meeting literal semi-ideal axes whose
boundary endpoints are separated and one of whose endpoints is bounded. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicGaussBonnet

open HyperbolicModel.Axial HyperbolicCollar

private def axisTestPoint (x : ℝ) : ℍ := ⟨⟨x, (1 : ℝ) / 8⟩, by norm_num⟩

private theorem axisTestPoint_continuous : Continuous axisTestPoint := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hEq : (fun x : ℝ => ((axisTestPoint x : ℍ) : ℂ)) =
      fun (x : ℝ) => (x : ℂ) + (((1 : ℝ) / 8 : ℝ) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [axisTestPoint, Complex.add_re, Complex.add_im]
  change Continuous (fun x : ℝ => ((axisTestPoint x : ℍ) : ℂ))
  rw [hEq]
  exact Complex.continuous_ofReal.add continuous_const

private theorem small_axis_advance (d : ℝ) (hd : (1 : ℝ) / 2 ≤ d) :
    ∃ t ∈ Icc 0 ((1 : ℝ) / 8), t * (d - t) = ((1 : ℝ) / 8) ^ 2 := by
  let h := (1 : ℝ) / 8
  have hhd : 0 ≤ d * d - 4 * h * h := by dsimp only [h]; nlinarith only [hd, sq_nonneg (d - 1/2)]
  let s := Real.sqrt (d * d - 4 * h * h)
  have hs : s ^ 2 = d * d - 4 * h * h := Real.sq_sqrt hhd
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs_d : s ≤ d := by
    by_contra! he
    have hbig := mul_pos (sub_pos.mpr he) (show 0 < s + d by linarith only [hd,hs₀])
    dsimp only [h] at hs
    nlinarith only [hbig, hs]
  let t := (d - s) / 2
  have ht₀ : 0 ≤ t := by dsimp only [t]; linarith only [hs_d]
  have ht_eq : t * (d - t) = h ^ 2 := by
    calc
      _ = (d * d - s ^ 2) / 4 := by dsimp only [t]; ring
      _ = _ := by rw [hs]; ring
  have ht_h : t ≤ h := by
    by_contra! he
    have ht_half : t ≤ d - t := by dsimp only [t]; linarith only [hs₀]
    have hsquare : t ^ 2 ≤ t * (d - t) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left ht_half ht₀
    have hbig := mul_pos (sub_pos.mpr he) (show 0 < t + h by dsimp only [h]; linarith only [ht₀])
    nlinarith only [hbig, ht_eq, hsquare]
  exact ⟨t,⟨ht₀,ht_h⟩,ht_eq⟩

/-- A fixed compact strip intersects every original semicircle whose
endpoints are separated by half a unit and one endpoint lies in [-1,1].
It also intersects each vertical axis based in that same interval. -/
theorem exists_compact_transversal_for_separated_endpoints :
    ∃ R ≥ 0,
      (∀ x y : ℝ, ∀ hxy : x < y, (1 : ℝ) / 2 ≤ y - x →
        (|x| ≤ 1 ∨ |y| ≤ 1) →
        (range (conjugateAxis (endpointFrame x y hxy)) ∩ closedBall UpperHalfPlane.I R).Nonempty) ∧
      ∀ x : ℝ, |x| ≤ 1 →
        ({z : ℍ | z.re = x} ∩ closedBall UpperHalfPlane.I R).Nonempty := by
  let K := axisTestPoint '' Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.image axisTestPoint_continuous
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  let R' := max R 0
  have hBall : K ⊆ closedBall UpperHalfPlane.I R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨R',le_max_right _ _, ?_, ?_⟩
  · intro x y hxy hd hxySmall
    obtain ⟨t,ht,htEq⟩ := small_axis_advance (y - x) hd
    rw [range_endpointFrame_axis x y hxy]
    rcases hxySmall with hx | hy
    · let z := axisTestPoint (x + t)
      refine ⟨z, ?_, hBall ⟨x + t,?_,rfl⟩⟩
      · change ((x + t) - x) * ((x + t) - y) + ((1 : ℝ) / 8) ^ 2 = 0
        nlinarith only [htEq]
      · obtain ⟨h₁,h₂⟩ := abs_le.mp hx
        exact ⟨by linarith only [h₁,ht.1], by linarith only [h₂,ht.2]⟩
    · let z := axisTestPoint (y - t)
      refine ⟨z, ?_, hBall ⟨y - t,?_,rfl⟩⟩
      · change ((y - t) - x) * ((y - t) - y) + ((1 : ℝ) / 8) ^ 2 = 0
        nlinarith only [htEq]
      · obtain ⟨h₁,h₂⟩ := abs_le.mp hy
        exact ⟨by linarith only [h₁,ht.2], by linarith only [h₂,ht.1]⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    exact ⟨axisTestPoint x,rfl,hBall ⟨x,⟨by linarith,by linarith⟩,rfl⟩⟩

private theorem mem_conjugateAxis_iff (P : SL(2, ℝ)) (z : ℍ) :
    z ∈ range (conjugateAxis P) ↔ (P⁻¹ • z).re = 0 := by
  rw [← mem_range_axis_iff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,(inv_smul_smul P (axis t)).symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,(congrArg (fun w : ℍ => P • w) ht).trans (smul_inv_smul P z)⟩

private theorem denominator_pos_of_first_bottom (P : SL(2, ℝ)) (z : ℍ) (h : P 1 0 ≠ 0) :
    0 < (-P 1 0 * z.re + P 0 0) ^ 2 + (-P 1 0 * z.im) ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr h) z.im_pos.ne'))

/-- The two ratios of the original frame columns are the actual endpoints
of its semicircular geodesic. Transposed endpoint order has the same range. -/
theorem range_conjugateAxis_eq_of_finite_columns (P : SL(2, ℝ))
    (hc : P 1 0 ≠ 0) (hd : P 1 1 ≠ 0) :
    range (conjugateAxis P) =
      {z : ℍ | (z.re - P 0 0 / P 1 0) * (z.re - P 0 1 / P 1 1) + z.im ^ 2 = 0} := by
  ext z
  rw [mem_conjugateAxis_iff, specialLinear_smul_re]
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]
  change ((P 1 1 * z.re + -P 0 1) * (-P 1 0 * z.re + P 0 0) +
          P 1 1 * -P 1 0 * z.im ^ 2) /
        ((-P 1 0 * z.re + P 0 0) ^ 2 + (-P 1 0 * z.im) ^ 2) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (denominator_pos_of_first_bottom P z hc).ne']
  change _ = 0 ↔ (z.re - P 0 0 / P 1 0) * (z.re - P 0 1 / P 1 1) + z.im ^ 2 = 0
  have hFactor :
      ((P 1 1 * z.re + -P 0 1) * (-P 1 0 * z.re + P 0 0) +
          P 1 1 * -P 1 0 * z.im ^ 2) =
        (-P 1 0 * P 1 1) * ((z.re - P 0 0 / P 1 0) * (z.re - P 0 1 / P 1 1) + z.im ^ 2) := by
    field_simp
    ring
  rw [hFactor, mul_eq_zero, or_iff_right (mul_ne_zero (neg_ne_zero.mpr hc) hd)]

/-- If the first frame column is the ideal point at infinity, the original
axis is the corresponding vertical line based at its finite second column. -/
theorem range_conjugateAxis_eq_of_first_infinite (P : SL(2, ℝ)) (hc : P 1 0 = 0) :
    range (conjugateAxis P) = {z : ℍ | z.re = P 0 1 / P 1 1} := by
  have hdet : P 0 0 * P 1 1 = 1 := by
    have h := P.property
    rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
  have ha : P 0 0 ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
  have hd : P 1 1 ≠ 0 := right_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
  ext z
  rw [mem_conjugateAxis_iff, specialLinear_smul_re]
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, hc, neg_zero, zero_mul, mul_zero,
    zero_add, add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  change (P 1 1 * z.re + -P 0 1) * P 0 0 / P 0 0 ^ 2 = 0 ↔ z.re = P 0 1 / P 1 1
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ ha), mul_eq_zero, or_iff_left ha,
    eq_div_iff hd]
  constructor <;> intro H <;> nlinarith only [H]

/-- If the second column is infinite, the same original axis is vertical
over the first column ratio. -/
theorem range_conjugateAxis_eq_of_second_infinite (P : SL(2, ℝ)) (hd : P 1 1 = 0) :
    range (conjugateAxis P) = {z : ℍ | z.re = P 0 0 / P 1 0} := by
  have hdet : -(P 0 1 * P 1 0) = 1 := by
    have h := P.property
    rwa [Matrix.det_fin_two, hd, mul_zero, zero_sub] at h
  have hb : P 0 1 ≠ 0 := by intro h; simp [h] at hdet
  have hc : P 1 0 ≠ 0 := by intro h; simp [h] at hdet
  ext z
  rw [mem_conjugateAxis_iff, specialLinear_smul_re]
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, hd, zero_mul, zero_add, add_zero]
  change -P 0 1 * (-P 1 0 * z.re + P 0 0) /
    ((-P 1 0 * z.re + P 0 0) ^ 2 + (-P 1 0 * z.im) ^ 2) = 0 ↔ z.re = P 0 0 / P 1 0
  rw [div_eq_zero_iff, or_iff_left (denominator_pos_of_first_bottom P z hc).ne',
    mul_eq_zero, or_iff_right (neg_ne_zero.mpr hb), eq_div_iff hc]
  constructor <;> intro H <;> nlinarith only [H]

end WP.Geometry.HyperbolicGaussBonnet
