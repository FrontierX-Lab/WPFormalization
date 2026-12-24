import Papers.WP.Proof.Geometry.ActualActiveVerticalIntervals

/-! The two nearest signed traces of a cusp pole. For a fixed horizontal
offset the return comes strictly earlier when the absolute trace drops
without changing sign. This forces the actual first-return word to be
adjacent to a trace of the opposite sign. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set MeasureTheory HyperbolicCusps HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem smallerMultiplier_anti {A B : SL(2, ℝ)} (hb : 2 ≤ |diagonalSum B|)
    (hlt : |diagonalSum B| < |diagonalSum A|) :
    smallerMultiplier A < smallerMultiplier B := by
  have hp : 0 < |diagonalSum B| / 2 := by linarith
  have hq : 0 < |diagonalSum A| / 2 := by linarith
  rw [smallerMultiplier, smallerMultiplier, Real.exp_lt_exp, neg_lt_neg_iff,
    Real.arcosh_lt_arcosh hp hq]
  linarith

theorem lowerHeight_lt_of_smaller_trace {A B : SL(2, ℝ)}
    (ha : 2 ≤ |diagonalSum A|) (hb : 2 ≤ |diagonalSum B|)
    (hc : A 1 0 ≠ 0) (hc' : |B 1 0| = |A 1 0|)
    (hlt : |diagonalSum B| < |diagonalSum A|) {x : ℝ}
    (hs : signedOffset B x = signedOffset A x) (hx : 0 < lowerHeight A x) :
    lowerHeight A x < lowerHeight B x := by
  have hr := (lowerHeight_pos_iff hc ha x).mp hx
  have hu := (descends_iff_offset A x hc ha).mp hr
  have hclA : clippedOffset A x = signedOffset A x := by
    rw [clippedOffset, max_eq_right hu.1.le, min_eq_right hu.2.le]
  have hclB : clippedOffset B x = signedOffset A x := by
    rw [clippedOffset, hs, max_eq_right hu.1.le,
      min_eq_right (hu.2.trans (smallerMultiplier_anti hb hlt)).le]
  have h2 : (B 1 0) ^ 2 = (A 1 0) ^ 2 := by
    calc
      (B 1 0) ^ 2 = |B 1 0| ^ 2 := (sq_abs (B 1 0)).symm
      _ = |A 1 0| ^ 2 := congrArg (fun t : ℝ => t ^ 2) hc'
      _ = (A 1 0) ^ 2 := sq_abs (A 1 0)
  have hden : 0 < |diagonalSum B| - signedOffset A x := by
    have := hu.2.trans_le (smallerMultiplier_spec ha).1
    linarith
  unfold lowerHeight at hx ⊢
  rw [hclA] at hx
  rw [hclA, hclB, h2, Real.sqrt_lt_sqrt_iff (Real.sqrt_pos.mp hx).le]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (div_lt_div_of_pos_left hu.1 hden
      (sub_lt_sub_right hlt _)) _) (sq_pos_of_ne_zero hc)

private theorem right_translation (A T : SL(2, ℝ)) (q : ℝ)
    (ht : T = unipotent q ∨ T = -unipotent q) (x : ℝ) (hb : 2 ≤ |diagonalSum (A * T)|) :
    |(A * T) 1 0| = |A 1 0| ∧
    |diagonalSum (A * T)| = |diagonalSum A + q * A 1 0| ∧
    signedOffset (A * T) x =
      if 0 ≤ diagonalSum A + q * A 1 0 then A 0 0 - A 1 0 * x else -(A 0 0 - A 1 0 * x) := by
  have ha : diagonalSum (A * unipotent q) = diagonalSum A + q * A 1 0 := by
    simp only [diagonalSum, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [unipotent]
    ring
  have hu (i : Fin 2) : (A * unipotent q) i 0 = A i 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [unipotent]
  rcases ht with rfl | rfl
  · simp only [signedOffset, hu, ha, and_self]
  · have hn : diagonalSum (A * -unipotent q) = -(diagonalSum A + q * A 1 0) := by
      rw [← ha, mul_neg]
      simp only [diagonalSum, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      ring
    have h (i : Fin 2) : (A * -unipotent q) i 0 = -A i 0 := by
      rw [mul_neg]
      exact congrArg Neg.neg (hu i)
    rw [hn, abs_neg] at hb
    have hne := abs_pos.mp (zero_lt_two.trans_le hb)
    refine ⟨by rw [h, abs_neg], by rw [hn, abs_neg], ?_⟩
    let t := diagonalSum A + q * A 1 0
    change t ≠ 0 at hne
    simp only [signedOffset, h, hn, neg_mul]
    change (if 0 ≤ -t then _ else _) = if 0 ≤ t then _ else _
    by_cases hp : 0 ≤ t
    · have hn' : ¬0 ≤ -t := not_le.mpr (neg_lt_zero.mpr (lt_of_le_of_ne hp hne.symm))
      rw [ite_eq_right hn', ite_eq_left hp]
      ring
    · have hn' : 0 ≤ -t := (neg_pos.mpr (lt_of_not_ge hp)).le
      rw [ite_eq_left hn', ite_eq_right hp]
      ring

private theorem nearest_shift (T c : ℝ) :
    ∃ n : ℤ, |n| = 1 ∧ (n : ℝ) * c = if 0 ≤ T then -|c| else |c| := by
  by_cases ht : 0 ≤ T
  · rw [ite_eq_left ht]
    rcases le_total 0 c with hc | hc
    · exact ⟨-1, by norm_num, by simp [abs_of_nonneg hc]⟩
    · exact ⟨1, by norm_num, by simp [abs_of_nonpos hc]⟩
  · rw [ite_eq_right ht]
    rcases le_total 0 c with hc | hc
    · exact ⟨1, by norm_num, by simp [abs_of_nonneg hc]⟩
    · exact ⟨-1, by norm_num, by simp [abs_of_nonpos hc]⟩

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (γ : Γ)
  (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)

include hu in
/-- The neighboring word with the same pole has opposite normalized
trace. Its unsigned trace completes the lower-left entry exactly. -/
theorem activeWord_adjacent_trace (a : {a : Γ // activeWord Γ a}) :
    ∃ n : ℤ, |n| = 1 ∧
      let b := a.val * γ ^ n
      |(b : SL(2, ℝ)) 1 0| = |(a.val : SL(2, ℝ)) 1 0| ∧
      |(a.val : SL(2, ℝ)) 1 0| = |diagonalSum a.val| + |diagonalSum b| := by
  let A : SL(2, ℝ) := a.val
  obtain ⟨x, hx, hm⟩ := a.property
  have hNonzero : A 1 0 ≠ 0 := by
    intro h
    change (a.val : SL(2, ℝ)) 1 0 = 0 at h
    simp [lowerHeight, h] at hx
  obtain ⟨n, hn, hq⟩ := nearest_shift (diagonalSum A) (A 1 0)
  let b := a.val * γ ^ n
  let T := (γ : SL(2, ℝ)) ^ n
  have he : T = unipotent (n : ℝ) ∨ T = -unipotent (n : ℝ) := by
    simpa only [inFrame, inv_one, one_mul, mul_one] using
      signed_inFrame_zpow_in_cusp_frame 1 γ 1 one_ne_zero hu n
  have hB : (b : SL(2, ℝ)) = A * T := by
    unfold b
    rw [Subgroup.coe_mul, Subgroup.coe_zpow]
  have ha := abs_diagonal_ge Γ a.val
  have hb := abs_diagonal_ge Γ b
  rw [hB] at hb
  obtain ⟨hc, ht, hs⟩ := right_translation A T n he x hb
  refine ⟨n, hn, ?_⟩
  change |(b : SL(2, ℝ)) 1 0| = |A 1 0| ∧
    |A 1 0| = |diagonalSum A| + |diagonalSum b|
  rw [hB, ht]
  refine ⟨hc, ?_⟩
  have hcA : 0 < |A 1 0| := abs_pos.mpr hNonzero
  by_cases hlt : |A 1 0| < |diagonalSum A|
  · have hcand : |diagonalSum (A * T)| < |diagonalSum A| ∧
        (0 ≤ diagonalSum A + (n : ℝ) * A 1 0 ↔ 0 ≤ diagonalSum A) := by
      rw [ht, hq]
      by_cases h : 0 ≤ diagonalSum A
      · rw [ite_eq_left h, abs_of_nonneg h]
        rw [abs_of_nonneg h] at hlt
        rw [abs_of_pos (by linarith : 0 < diagonalSum A + -|A 1 0|)]
        exact ⟨by linarith, iff_of_true (by linarith) h⟩
      · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
        rw [abs_of_neg (lt_of_not_ge h)] at hlt
        rw [abs_of_neg (by linarith : diagonalSum A + |A 1 0| < 0)]
        exact ⟨by linarith, iff_of_false (by linarith) h⟩
    have hoff : signedOffset (A * T) x = signedOffset A x := by
      rw [hs]
      simp only [signedOffset]
      simp only [hcand.2]
    have hmax := hm b
    rw [hB] at hmax
    exact False.elim (hmax.not_gt (lowerHeight_lt_of_smaller_trace ha hb
      hNonzero hc hcand.1 hoff hx))
  · rw [hq]
    by_cases h : 0 ≤ diagonalSum A
    · rw [ite_eq_left h, abs_of_nonneg h]
      rw [abs_of_nonneg h] at hlt
      rw [abs_of_nonpos (by linarith : diagonalSum A + -|A 1 0| ≤ 0)]
      ring
    · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
      rw [abs_of_neg (lt_of_not_ge h)] at hlt
      rw [abs_of_nonneg (by linarith : 0 ≤ diagonalSum A + |A 1 0|)]
      ring

end WP.Geometry.HyperbolicGaps
