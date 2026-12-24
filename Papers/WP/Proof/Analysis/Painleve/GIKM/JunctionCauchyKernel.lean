import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The cross-ray Cauchy kernel at a genuine contour junction is controlled
by the weighted half-line kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex MeasureTheory Set

/-- The chord of two unit rays with distinct directions bounds the
cross-ray denominator with the exact half-angle factor. -/
theorem norm_ray_difference_ge_half_angle {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (‖v - w‖ / 2) * (s + t) ≤ ‖(s : ℂ) * v - (t : ℂ) * w‖ := by
  have h₂ : ‖v - w‖ ≤ 2 := by
    calc
      _ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [hv, hw]; norm_num
  have hvn : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by simp only [hv, one_pow]
    rw [Complex.sq_norm, normSq_apply] at h
    simpa only [pow_two] using h
  have hwn : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by simp only [hw, one_pow]
    rw [Complex.sq_norm, normSq_apply] at h
    simpa only [pow_two] using h
  have hSq : ‖(s : ℂ) * v - (t : ℂ) * w‖ ^ 2 =
      (s - t) ^ 2 + s * t * ‖v - w‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (s ^ 2 - s * t) * hvn + (t ^ 2 - s * t) * hwn
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [hSq]
  have hD : 0 ≤ 4 - ‖v - w‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by positivity : 0 ≤ 2 + ‖v - w‖)]
  nlinarith [mul_nonneg hD (sq_nonneg (s - t))]

/-- The inverse square-root Schur weight has the stated finite integral
for the literal kernel of two distinct rays. -/
theorem integral_halfLine_cauchy_weight {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, (Real.sqrt t)⁻¹ / (s + t)) = Real.pi / Real.sqrt s := by
  let a := Real.sqrt s
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have ha₂ : a ^ 2 = s := Real.sq_sqrt hs.le
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  have ht :
      (∫ x : ℝ in Ioi 0, (2 * x ^ ((2 : ℝ) - 1)) •
        ((Real.sqrt (x ^ (2 : ℝ)))⁻¹ / (s + x ^ (2 : ℝ)))) =
        ∫ x : ℝ in Ioi 0, 2 * (s + x ^ 2)⁻¹ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      Real.sqrt_sq hx'.le, smul_eq_mul]
    field_simp [hx'.ne', (add_pos_of_pos_of_nonneg hs (sq_nonneg x)).ne']
  rw [ht, integral_const_mul]
  have hscale := integral_comp_mul_left_Ioi' (fun x : ℝ => (s + x ^ 2)⁻¹) 0 ha
  simp only [smul_eq_mul, mul_zero] at hscale
  rw [← hscale]
  have he : (∫ x : ℝ in Ioi 0, (s + (a * x) ^ 2)⁻¹) =
      ∫ x : ℝ in Ioi 0, s⁻¹ * (1 + x ^ 2)⁻¹ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only
    rw [mul_pow, ha₂, ← mul_one_add, mul_inv]
  rw [he, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
    ← ha₂, Real.sqrt_sq ha.le]
  change 2 * (a * ((a ^ 2)⁻¹ * (Real.pi / 2))) = Real.pi / a
  field_simp [ha.ne']

end WP.Analysis.PainleveCauchyActual
