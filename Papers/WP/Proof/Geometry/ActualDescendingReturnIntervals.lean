import Papers.WP.Proof.Geometry.ActualVerticalRayCrossing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The endpoint coordinate of a one-sided self-intersection. For each
deck word the descending return interval is a genuine Euclidean interval
whose width is the exponential of minus the half-length divided by the
absolute lower-left matrix entry. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

def diagonalSum (A : SL(2, ℝ)) : ℝ := A 0 0 + A 1 1

def smallerMultiplier (A : SL(2, ℝ)) : ℝ :=
  Real.exp (-Real.arcosh (|diagonalSum A| / 2))

def signedOffset (A : SL(2, ℝ)) (x : ℝ) : ℝ :=
  if 0 ≤ diagonalSum A then A 0 0 - A 1 0 * x else -(A 0 0 - A 1 0 * x)

def descends (A : SL(2, ℝ)) (x : ℝ) : Prop :=
  ∃ z : ℍ, z.re = x ∧ (A • z).re = x ∧ (A • z).im < z.im

theorem smallerMultiplier_pos (A : SL(2, ℝ)) : 0 < smallerMultiplier A := Real.exp_pos _

theorem smallerMultiplier_spec {A : SL(2, ℝ)} (h : 2 ≤ |diagonalSum A|) :
    smallerMultiplier A ≤ 1 ∧
      |diagonalSum A| = smallerMultiplier A + (smallerMultiplier A)⁻¹ := by
  have he : 1 ≤ |diagonalSum A| / 2 := by linarith
  unfold smallerMultiplier
  refine ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.arcosh_nonneg he)), ?_⟩
  rw [← Real.exp_neg, neg_neg]
  have hc := Real.cosh_arcosh he
  rw [Real.cosh_eq] at hc
  linarith

private theorem strict_root {s t r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (h : t + s = r + r⁻¹) :
    0 < t * s ∧ t * s < 1 ∧ |t| < |s| ↔ 0 < t ∧ t < r := by
  have hi : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr hr'
  have he : (t - r) * (r⁻¹ - t) = t * s - 1 := by
    linear_combination -t * h - inv_mul_cancel₀ hr.ne'
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨ht, hs⟩ : 0 < t ∧ 0 < s := by
      rcases mul_pos_iff.mp h₀ with ha | ha
      · exact ha
      · linarith [ha.1, ha.2]
    rw [abs_of_pos ht, abs_of_pos hs] at h₂
    have ht' : t < 1 := by nlinarith [mul_lt_mul_of_pos_left h₂ ht]
    refine ⟨ht, ?_⟩
    by_contra! hn
    linarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (ht'.le.trans hi))]
  · rintro ⟨ht, ht'⟩
    have hs : 1 < s := by linarith
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr ht')
      (sub_pos.mpr (ht'.trans_le (hr'.trans hi)))
    refine ⟨mul_pos ht (zero_lt_one.trans hs), by linarith, ?_⟩
    rw [abs_of_pos ht, abs_of_pos (zero_lt_one.trans hs)]
    linarith

theorem height_div (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).im = z.im / ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
  simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  simp [UpperHalfPlane.denom, Complex.normSq_apply, sq]

theorem real_intersection (A : SL(2, ℝ)) (hc : A 1 0 ≠ 0) (z : ℍ)
    (he : (A • z).re = z.re) :
    (A 0 0 - A 1 0 * z.re) *
        ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) =
      A 1 0 * z.re + A 1 1 := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have hz : ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne'))).ne'
  have hr :
      ((A 0 0 * z.re + A 0 1) * (A 1 0 * z.re + A 1 1) +
        A 0 0 * z.im * (A 1 0 * z.im)) /
        ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) = z.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.div_re,
      ← add_div] at he
    simpa [Complex.normSq_apply, sq] using he
  have h₁ := (div_eq_iff hz).mp hr
  linear_combination A 1 0 * h₁ + (A 1 0 * z.re + A 1 1) * hd

private theorem matrix_slot_test {s t y c : ℝ} (hc : c ≠ 0) (hy : 0 < y)
    (hne : t + s ≠ 0) (h : t * (s ^ 2 + (c * y) ^ 2) = s) :
    y / (s ^ 2 + (c * y) ^ 2) < y ↔ 0 < t * s ∧ t * s < 1 ∧ |t| < |s| := by
  let D := s ^ 2 + (c * y) ^ 2
  have hcy := sq_pos_of_ne_zero (mul_ne_zero hc hy.ne')
  have hd : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) hcy
  by_cases hs : s = 0
  · subst s
    have ht : t = 0 := (mul_eq_zero.mp h).resolve_right hd.ne'
    exact (hne (by rw [ht, add_zero])).elim
  have ht : t ≠ 0 := left_ne_zero_of_mul (h.trans_ne hs)
  have ha : |s| = |t| * D := by
    change t * D = s at h
    exact (congrArg abs h.symm).trans ((abs_mul _ _).trans (by rw [abs_of_pos hd]))
  have h₀ : 0 < t * s := by
    rw [show s = t * D from h.symm, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero ht) hd
  have h₁ : t * s < 1 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    rw [mul_right_comm t s D, show t * D = s from h, one_mul]
    calc
      s * s = s ^ 2 := by ring
      _ < D := lt_add_of_pos_right (s ^ 2) hcy
  rw [and_iff_right h₀, and_iff_right h₁, ha, div_lt_iff₀ hd]
  change y < y * D ↔ |t| < |t| * D
  rw [lt_mul_iff_one_lt_right hy, lt_mul_iff_one_lt_right (abs_pos.mpr ht)]

theorem raw_descends_iff (A : SL(2, ℝ)) (x : ℝ) (hc : A 1 0 ≠ 0)
    (ht : 2 ≤ |diagonalSum A|) :
    descends A x ↔ crosses A x ∧ |A 0 0 - A 1 0 * x| < |A 1 0 * x + A 1 1| := by
  have hn (z : ℍ) : A 0 0 - A 1 0 * z.re + (A 1 0 * z.re + A 1 1) ≠ 0 := by
    rw [show A 0 0 - A 1 0 * z.re + (A 1 0 * z.re + A 1 1) = diagonalSum A by
      unfold diagonalSum; ring]
    exact abs_pos.mp (lt_of_lt_of_le zero_lt_two ht)
  have he (z : ℍ) (hz : (A • z).re = z.re) :
      (A • z).im < z.im ↔
        crosses A z.re ∧ |A 0 0 - A 1 0 * z.re| < |A 1 0 * z.re + A 1 1| := by
    rw [height_div, matrix_slot_test hc z.im_pos (hn z) (real_intersection A hc z hz)]
    simp only [crosses, hc, ne_eq, not_false_eq_true, true_and, mem_Ioo, and_assoc]
  constructor
  · rintro ⟨z, rfl, hz, hi⟩
    exact (he z hz).mp hi
  · rintro ⟨h, hu⟩
    obtain ⟨z, hz, hz'⟩ := crosses_intersection h
    subst x
    exact ⟨z, rfl, hz', (he z hz').mpr ⟨h, hu⟩⟩

/-- The return direction selects the short side of the quadratic:
the height of the transformed point is strictly smaller. -/
theorem descends_iff_offset (A : SL(2, ℝ)) (x : ℝ) (hc : A 1 0 ≠ 0)
    (ht : 2 ≤ |diagonalSum A|) :
    descends A x ↔ signedOffset A x ∈ Ioo 0 (smallerMultiplier A) := by
  obtain ⟨hr, he⟩ := smallerMultiplier_spec ht
  have hp := smallerMultiplier_pos A
  rw [raw_descends_iff A x hc ht]
  change (A 1 0 ≠ 0 ∧ _ ∈ Ioo (0 : ℝ) 1) ∧ _ ↔ _
  rw [and_iff_right hc, mem_Ioo, and_assoc, signedOffset, mem_Ioo]
  by_cases h : 0 ≤ diagonalSum A
  · rw [ite_eq_left h]
    apply strict_root hp hr
    rw [← he, abs_of_nonneg h, diagonalSum]
    ring
  · rw [ite_eq_right h]
    have heq : -(A 0 0 - A 1 0 * x) + -(A 1 0 * x + A 1 1) =
        smallerMultiplier A + (smallerMultiplier A)⁻¹ := by
      rw [← he, abs_of_neg (lt_of_not_ge h), diagonalSum]
      ring
    simpa only [neg_mul_neg, abs_neg] using strict_root hp hr heq

private theorem affine_width (a c r : ℝ) (hc : c ≠ 0) :
    volume {x | a - c * x ∈ Ioo 0 r} = ENNReal.ofReal (r / |c|) := by
  rcases hc.lt_or_gt with h | h
  · have he : {x | a - c * x ∈ Ioo 0 r} = Ioo (a / c) ((a - r) / c) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ioo, div_lt_iff_of_neg h, lt_div_iff_of_neg h]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [he, Real.volume_Ioo, abs_of_neg h]
    congr 1
    ring
  · have he : {x | a - c * x ∈ Ioo 0 r} = Ioo ((a - r) / c) (a / c) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ioo, div_lt_iff₀ h, lt_div_iff₀ h]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [he, Real.volume_Ioo, abs_of_pos h]
    congr 1
    ring

theorem volume_descends (A : SL(2, ℝ)) (hc : A 1 0 ≠ 0) (ht : 2 ≤ |diagonalSum A|) :
    volume {x | descends A x} =
      ENNReal.ofReal (smallerMultiplier A / |A 1 0|) := by
  simp_rw [descends_iff_offset A _ hc ht, signedOffset]
  by_cases h : 0 ≤ diagonalSum A
  · simp only [ite_eq_left h]
    exact affine_width _ _ _ hc
  · simp only [ite_eq_right h]
    have he (x : ℝ) : -(A 0 0 - A 1 0 * x) = -A 0 0 - -A 1 0 * x := by ring
    simp_rw [he]
    rw [affine_width _ _ _ (neg_ne_zero.mpr hc), abs_neg]

/-- Adjacent opposite-sign trace intervals sharing the same pole give
the exact half-gap factor in the two-cuff recursion. -/
theorem adjacent_interval_width (A B : SL(2, ℝ))
    (ha : 2 ≤ |diagonalSum A|) (hb : 2 ≤ |diagonalSum B|)
    (hc : |A 1 0| = |diagonalSum A| + |diagonalSum B|) (hd : |B 1 0| = |A 1 0|) :
    volume {x | descends A x} + volume {x | descends B x} =
      ENNReal.ofReal (1 + Real.exp (Real.arcosh (|diagonalSum A| / 2) +
        Real.arcosh (|diagonalSum B| / 2)))⁻¹ := by
  have ha' : 0 < |A 1 0| := by linarith
  have hb' : 0 < |B 1 0| := by rwa [hd]
  rw [volume_descends A (abs_pos.mp ha') ha, volume_descends B (abs_pos.mp hb') hb, hd,
    ← ENNReal.ofReal_add (div_pos (smallerMultiplier_pos A) ha').le
      (div_pos (smallerMultiplier_pos B) ha').le,
    ← add_div, Real.exp_add]
  apply congrArg ENNReal.ofReal
  have he : |A 1 0| = (smallerMultiplier A + smallerMultiplier B) *
      (1 + Real.exp (Real.arcosh (|diagonalSum A| / 2)) *
        Real.exp (Real.arcosh (|diagonalSum B| / 2))) := by
    have heA := (smallerMultiplier_spec ha).2
    have heB := (smallerMultiplier_spec hb).2
    have hi (C : SL(2, ℝ)) :
        Real.exp (Real.arcosh (|diagonalSum C| / 2)) = (smallerMultiplier C)⁻¹ := by
      rw [smallerMultiplier, Real.exp_neg, inv_inv]
    rw [hi, hi, hc, heA, heB]
    have hp := smallerMultiplier_pos A
    have hq := smallerMultiplier_pos B
    field_simp
    ring
  rw [he, ← div_div, div_self (add_pos (smallerMultiplier_pos A)
    (smallerMultiplier_pos B)).ne', one_div]

end WP.Geometry.HyperbolicGaps
