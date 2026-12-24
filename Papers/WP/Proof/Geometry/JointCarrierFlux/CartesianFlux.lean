import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Interval ContDiff
namespace WP.V5.Stage1.JointCarrierFlux

/-- True coordinate derivative of the Busemann one-form coefficient 1/y. -/
theorem reciprocal_height_fderiv (p v : ℝ × ℝ) (hy : 0 < p.2) :
    fderiv ℝ (fun q : ℝ × ℝ => 1/q.2) p v = -v.2 / p.2^2 := by
  have h := (hasFDerivAt_inv hy.ne').comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  rw [show (fun q : ℝ × ℝ => 1/q.2) = (fun q : ℝ × ℝ => q.2⁻¹) by
    funext q; simp]
  change (fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ Prod.snd) p) v = _
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply,div_eq_mul_inv]

/-- d(dx/y)=dx∧dy/y², with exactly the standard area sign and no factor. -/
theorem upper_half_plane_curl (p : ℝ × ℝ) (hy : 0 < p.2) :
    fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (1,0) -
      fderiv ℝ (fun q : ℝ × ℝ => 1/q.2) p (0,1) = 1/p.2^2 := by
  rw [reciprocal_height_fderiv p (0,1) hy]
  simp [one_div,neg_div]

/-- The actual dx/y covector is bounded by the standard Poincare
coordinate speed. This states a pointwise formula, not a quotient length. -/
theorem horizontal_flux_abs_le_speed (y : ℝ) (hy : 0 < y) (v : ℂ) :
    |v.re/y| ≤ ‖v‖/y := by
  rw [abs_div,abs_of_pos hy]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm v) hy.le

/-- For an actual C1 coordinate curve, its dx/y line integral is bounded
by the integral of its Poincare coordinate speed. No new curve or length
object and no premise about the desired integral bound is introduced. -/
theorem horizontal_line_integral_abs_le_speed_integral
    (gamma : ℝ → ℂ) (hgamma : ContDiff ℝ 1 gamma) (a b : ℝ) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, 0 < (gamma t).im) :
    |∫ t in a..b, (deriv gamma t).re/(gamma t).im| ≤
      ∫ t in a..b, ‖deriv gamma t‖/(gamma t).im := by
  have hv := hgamma.continuous_deriv_one
  have hz := Complex.continuous_im.comp hgamma.continuous
  have hf : ContinuousOn (fun t => (deriv gamma t).re/(gamma t).im) (Icc a b) :=
    (Complex.continuous_re.comp hv).continuousOn.div hz.continuousOn (fun t ht => (hy t ht).ne')
  have hg : ContinuousOn (fun t => ‖deriv gamma t‖/(gamma t).im) (Icc a b) :=
    hv.norm.continuousOn.div hz.continuousOn (fun t ht => (hy t ht).ne')
  calc
    _ ≤ ∫ t in a..b, |(deriv gamma t).re/(gamma t).im| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ _ := intervalIntegral.integral_mono_on hab
      (hf.abs.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab)
      (fun t ht => horizontal_flux_abs_le_speed _ (hy t ht) _)

end WP.V5.Stage1.JointCarrierFlux
