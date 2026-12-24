import Papers.WP.Proof.Geometry.ActualDescendingReturnIntervals

/-! A continuous lower-height function on the entire horocyclic line.
A positive value is exactly a descending double point for the chosen
word with a nonvertical translate. The value at both ends is zero. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set
open scoped UpperHalfPlane MatrixGroups

def clippedOffset (A : SL(2, ℝ)) (x : ℝ) :=
  min (smallerMultiplier A) (max 0 (signedOffset A x))

def lowerHeight (A : SL(2, ℝ)) (x : ℝ) : ℝ :=
  let t := clippedOffset A x
  Real.sqrt ((t / (|diagonalSum A| - t) - t ^ 2) / (A 1 0) ^ 2)

theorem lowerHeight_nonneg (A : SL(2, ℝ)) (x : ℝ) : 0 ≤ lowerHeight A x :=
  Real.sqrt_nonneg _

theorem continuous_lowerHeight (A : SL(2, ℝ)) (ht : 2 ≤ |diagonalSum A|) :
    Continuous (lowerHeight A) := by
  have h₀ : Continuous (signedOffset A) := by
    unfold signedOffset
    by_cases h : 0 ≤ diagonalSum A <;> simp only [h, ↓reduceIte] <;> fun_prop
  have h₁ : Continuous (clippedOffset A) :=
    continuous_const.min (continuous_const.max h₀)
  have hne (x : ℝ) : |diagonalSum A| - clippedOffset A x ≠ 0 := by
    have hu : clippedOffset A x ≤ 1 :=
      (min_le_left _ _).trans (smallerMultiplier_spec ht).1
    linarith
  exact Real.continuous_sqrt.comp
    (((h₁.div (continuous_const.sub h₁) hne).sub (h₁.pow 2)).div_const _)

private theorem lowerHeight_boundary {A : SL(2, ℝ)} {x : ℝ}
    (ht : 2 ≤ |diagonalSum A|) (h : signedOffset A x ∉ Ioo 0 (smallerMultiplier A)) :
    lowerHeight A x = 0 := by
  have hp := smallerMultiplier_pos A
  change Real.sqrt ((clippedOffset A x / (|diagonalSum A| - clippedOffset A x) -
    (clippedOffset A x) ^ 2) / (A 1 0) ^ 2) = 0
  unfold clippedOffset
  by_cases hx : 0 < signedOffset A x
  · have hu : smallerMultiplier A ≤ signedOffset A x := not_lt.mp fun h' => h ⟨hx, h'⟩
    have hden : |diagonalSum A| - smallerMultiplier A = (smallerMultiplier A)⁻¹ := by
      linarith only [(smallerMultiplier_spec ht).2]
    have hzero : smallerMultiplier A / (smallerMultiplier A)⁻¹ -
        (smallerMultiplier A) ^ 2 = 0 := by
      rw [div_inv_eq_mul]
      ring
    rw [max_eq_right hx.le, min_eq_left hu, hden, hzero, zero_div, Real.sqrt_zero]
  · simp [max_eq_left (le_of_not_gt hx), min_eq_right hp.le]

private theorem profile_square {s t c y : ℝ} (hs : s ≠ 0) (hc : c ≠ 0)
    (he : t * (s ^ 2 + (c * y) ^ 2) = s) :
    (t / s - t ^ 2) / c ^ 2 = (y / (s ^ 2 + (c * y) ^ 2)) ^ 2 := by
  have hD := right_ne_zero_of_mul (he.trans_ne hs)
  rw [(eq_div_iff hD).mpr he]
  field_simp
  ring

theorem lowerHeight_eq {A : SL(2, ℝ)} (hc : A 1 0 ≠ 0) (ht : 2 ≤ |diagonalSum A|)
    (z : ℍ) (he : (A • z).re = z.re) (hlo : (A • z).im < z.im) :
    lowerHeight A z.re = (A • z).im := by
  have hi := (descends_iff_offset A z.re hc ht).mp ⟨z, rfl, he, hlo⟩
  have hcl : clippedOffset A z.re = signedOffset A z.re := by
    rw [clippedOffset, max_eq_right hi.1.le, min_eq_right hi.2.le]
  let t := A 0 0 - A 1 0 * z.re
  let s := A 1 0 * z.re + A 1 1
  have hrel : t * (s ^ 2 + (A 1 0 * z.im) ^ 2) = s := real_intersection A hc z he
  have hs : s ≠ 0 := by
    intro hn
    have hp : 0 < s ^ 2 + (A 1 0 * z.im) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne'))
    have ht₀ : t = 0 := (mul_eq_zero.mp (hrel.trans hn)).resolve_right hp.ne'
    have hx : diagonalSum A = 0 := by unfold diagonalSum; unfold s at hn; unfold t at ht₀; linarith
    rw [hx, abs_zero] at ht
    linarith
  have hx : |diagonalSum A| - signedOffset A z.re =
      if 0 ≤ diagonalSum A then s else -s := by
    unfold signedOffset
    split
    · rename_i h
      rw [abs_of_nonneg h]
      unfold s diagonalSum
      ring
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      unfold s diagonalSum
      ring
  have hy : (A • z).im = z.im / (s ^ 2 + (A 1 0 * z.im) ^ 2) := height_div A z
  change Real.sqrt ((clippedOffset A z.re / (|diagonalSum A| - clippedOffset A z.re) -
    (clippedOffset A z.re) ^ 2) / (A 1 0) ^ 2) = (A • z).im
  rw [hcl, hx, ← Real.sqrt_sq (A • z).im_pos.le]
  apply congrArg Real.sqrt
  rw [hy]
  by_cases h : 0 ≤ diagonalSum A
  · simp only [signedOffset, ite_eq_left h]
    exact profile_square hs hc hrel
  · simp only [signedOffset, ite_eq_right h, neg_div_neg_eq, neg_sq]
    exact profile_square hs hc hrel

theorem lowerHeight_pos_iff {A : SL(2, ℝ)} (hc : A 1 0 ≠ 0) (ht : 2 ≤ |diagonalSum A|) (x : ℝ) :
    0 < lowerHeight A x ↔ descends A x := by
  constructor
  · intro hh
    apply (descends_iff_offset A x hc ht).mpr
    by_contra h
    exact hh.ne' (lowerHeight_boundary ht h)
  · rintro ⟨z, rfl, he, hi⟩
    rw [lowerHeight_eq hc ht z he hi]
    exact UpperHalfPlane.im_pos _

end WP.Geometry.HyperbolicGaps
