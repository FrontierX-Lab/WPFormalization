import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The elementary cylinder's diagonal displacement in the fixed area
coordinate has a continuous parabolic limit and a uniform repetition bound. -/

noncomputable section
set_option autoImplicit false

open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

private def repetitionSlope (n : ℤ) (ell : ℝ) : ℝ :=
  dslope (fun x : ℝ => Real.sinh ((n : ℝ) * x / 2)) 0 ell

private theorem continuous_repetitionSlope (n : ℤ) : Continuous (repetitionSlope n) := by
  have h : Differentiable ℝ (fun x : ℝ => Real.sinh ((n : ℝ) * x / 2)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro ell
  rcases eq_or_ne ell 0 with rfl | hne
  · exact continuousAt_dslope_same.mpr (h 0)
  · exact (continuousAt_dslope_of_ne hne).mpr (h ell).continuousAt

private theorem repetitionSlope_zero (n : ℤ) : repetitionSlope n 0 = (n : ℝ) / 2 := by
  have hin : HasDerivAt (fun x : ℝ => (n : ℝ) * x / 2) ((n : ℝ) / 2) 0 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).div_const 2
  have h := (Real.hasDerivAt_sinh ((n : ℝ) * 0 / 2)).comp 0 hin
  simp only [mul_zero,zero_div,Real.cosh_zero,one_mul] at h
  exact (dslope_same _ _).trans h.deriv

private theorem repetitionSlope_pos_waist (n : ℤ) (ell : ℝ) (h : ell ≠ 0) :
    repetitionSlope n ell = Real.sinh ((n : ℝ) * ell / 2) / ell := by
  rw [repetitionSlope,dslope_of_ne _ h,slope_def_field,mul_zero,zero_div,Real.sinh_zero,sub_zero,sub_zero]

/-- Twice the cosine minus two of the distance for the n-th deck
translate at fixed signed area coordinate, including its cusp value. -/
def pinchingCylinderDiagonalDisplacement (ell a : ℝ) (n : ℤ) : ℝ :=
  4 * (ell ^ 2 + a ^ 2) * repetitionSlope n ell ^ 2

theorem continuous_pinchingCylinderDiagonalDisplacement (n : ℤ) :
    Continuous (fun p : ℝ × ℝ => pinchingCylinderDiagonalDisplacement p.1 p.2 n) := by
  unfold pinchingCylinderDiagonalDisplacement
  exact (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mul
    (((continuous_repetitionSlope n).comp continuous_fst).pow 2)

theorem pinchingCylinderDiagonalDisplacement_zero (a : ℝ) (n : ℤ) :
    pinchingCylinderDiagonalDisplacement 0 a n = (a * (n : ℝ)) ^ 2 := by
  rw [pinchingCylinderDiagonalDisplacement,repetitionSlope_zero]
  ring

theorem pinchingCylinderDiagonalDisplacement_pos_waist (ell a : ℝ) (n : ℤ) (h : ell ≠ 0) :
    pinchingCylinderDiagonalDisplacement ell a n =
      4 * (ell ^ 2 + a ^ 2) * (Real.sinh ((n : ℝ) * ell / 2) / ell) ^ 2 := by
  rw [pinchingCylinderDiagonalDisplacement,repetitionSlope_pos_waist n ell h]

/-- The positive-waist and cusp displacement are bounded below by the
same quadratic in the original deck repetition and physical area. -/
theorem pinchingCylinderDiagonalDisplacement_lower (ell a : ℝ) (n : ℤ) (h : 0 ≤ ell) :
    (a * (n : ℝ)) ^ 2 ≤ pinchingCylinderDiagonalDisplacement ell a n := by
  rcases eq_or_lt_of_le h with rfl | hp
  · rw [pinchingCylinderDiagonalDisplacement_zero]
  rw [pinchingCylinderDiagonalDisplacement_pos_waist _ _ _ hp.ne']
  have hSinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
      exact Real.self_le_sinh_iff.mpr hx
    · rw [← abs_neg x,← abs_neg (Real.sinh x),← Real.sinh_neg]
      have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
      rw [abs_of_nonneg hx',abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx')]
      exact Real.self_le_sinh_iff.mpr hx'
  have hDiv := div_le_div_of_nonneg_right (hSinh ((n : ℝ) * ell / 2)) hp.le
  rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num),abs_mul,abs_of_nonneg hp.le] at hDiv
  have hL : |(n : ℝ)| / 2 ≤ |Real.sinh ((n : ℝ) * ell / 2) / ell| := by
    rw [abs_div,abs_of_nonneg hp.le]
    convert hDiv using 1
    field_simp [hp.ne']
  have hSq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hL
  rw [sq_abs,div_pow,sq_abs] at hSq
  calc
    (a * (n : ℝ)) ^ 2 = 4 * a ^ 2 * ((n : ℝ) ^ 2 / 2 ^ 2) := by ring
    _ ≤ 4 * a ^ 2 * (Real.sinh ((n : ℝ) * ell / 2) / ell) ^ 2 :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ell]) (sq_nonneg _)

end WP.V5.Spectral.SchulzeExact
