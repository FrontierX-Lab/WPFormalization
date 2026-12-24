import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelBetaIntegral
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The true free hyperbolic Green kernel equals its real Abel form
with the normalizing constant retained. -/

noncomputable section
set_option autoImplicit false

open Complex MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

/-- On the real initial line, the explicit Green kernel has the
unit-ray Abel representation with its exact inverse circumference. -/
theorem free_hyperbolic_resolvent_kernel_abel_unit (s a : ℝ)
    (hs : 1 < s) (ha : 0 < a) (ha' : a < 1) :
    freeHyperbolicResolventKernel (s : ℂ) (greenAbelDisplacement a) =
      (((a ^ s / (2 * Real.pi) * ∫ y in (0 : ℝ)..1, greenAbelUnitIntegrand s a y) : ℝ) : ℂ) := by
  let t := greenAbelDisplacement a
  let B := greenNormalizedBetaIntegrand s a
  let K (x : ℝ) : ℂ :=
    ((4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)) *
      ((x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((s : ℂ) - 1) *
        ((4 * x + t : ℝ) : ℂ) ^ (-(s : ℂ)))
  have ht : 0 < t := by
    unfold t greenAbelDisplacement
    exact div_pos (pow_pos (sub_pos.mpr ha') 2) ha
  have hCast (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      K x = (((B x / Real.pi) : ℝ) : ℂ) := by
    have hP : 0 ≤ 4 * x + t :=
      (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hx.1.le) ht).le
    have hOne : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hNeg : (((4*x+t) ^ (-s) : ℝ) : ℂ) = ((4*x+t : ℝ) : ℂ) ^ (-(s : ℂ)) := by
      rw [Complex.ofReal_cpow hP,Complex.ofReal_neg]
    unfold K B greenNormalizedBetaIntegrand
    change ((4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)) *
      ((x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((s : ℂ) - 1) *
        ((4 * x + t : ℝ) : ℂ) ^ (-(s : ℂ))) =
      ↑((4 : ℝ) ^ (s - 1) * x ^ (s - 1) * (1 - x) ^ (s - 1) / (4 * x + t) ^ s / Real.pi)
    rw [← hNeg,Real.rpow_neg hP,Complex.ofReal_inv]
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_cpow h4,
      Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow hOne,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  have hRow : freeHyperbolicResolventKernel (s : ℂ) t = ∫ x in Ioo (0 : ℝ) 1, K x := by
    change ((4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)) *
      (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ ((s : ℂ) - 1) *
        (1 - (x : ℂ)) ^ ((s : ℂ) - 1) *
          ((4*x+t : ℝ) : ℂ) ^ (-(s : ℂ))) = _
    simp only [K,integral_const_mul]
  have hIntegral : (∫ x in Ioo (0 : ℝ) 1, K x) =
      ((∫ x in Ioo (0 : ℝ) 1, B x / Real.pi : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hCast x hx
  have hB : (∫ x in Ioo (0 : ℝ) 1, B x) = (∫ x in (0 : ℝ)..1, B x) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [hRow,hIntegral,integral_div,hB,green_abel_beta_integral s a hs ha ha']
  congr 1
  ring

/-- Reexpress the exact displacement at positive physical distance
using the real Abel parameter. -/
theorem green_abel_displacement_exp_neg (r : ℝ) :
    greenAbelDisplacement (Real.exp (-r)) = 2 * (Real.cosh r - 1) := by
  have he : Real.exp (-r) ≠ 0 := (Real.exp_pos _).ne'
  have hInv : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel,Real.exp_zero]
  rw [greenAbelDisplacement,Real.cosh_eq]
  apply (div_eq_iff he).mpr
  linear_combination -hInv

end WP.V5.Spectral.SchulzeExact
