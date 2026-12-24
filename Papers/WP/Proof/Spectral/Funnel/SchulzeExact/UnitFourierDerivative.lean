import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The unit-period Fourier derivative identities needed on the fixed
compact chart, including the zero frequency. -/

noncomputable section
set_option autoImplicit false

open Complex MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

private theorem unitInterval_pos : (0 : ℝ) < 1 := zero_lt_one

/-- Exact integration by parts on a unit interval. Matching boundary
values remove the only boundary term, including at frequency zero. -/
theorem unit_fourierCoeff_derivative (u v : ℝ → ℂ) (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : Continuous v) (hEnd : u 1 = u 0) (n : ℤ) :
    fourierCoeffOn unitInterval_pos v n = (2 * Real.pi * I * (n : ℂ)) *
      fourierCoeffOn unitInterval_pos u n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.cast_zero,mul_zero,zero_mul,sub_zero,div_one,one_smul,neg_zero,fourier_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
      (hv.intervalIntegrable 0 1),hEnd,sub_self]
  · have hParts := fourierCoeffOn_of_hasDerivAt unitInterval_pos hn
      (fun x _ => hu x) (hv.intervalIntegrable 0 1)
    simp only [hEnd,sub_self,mul_zero,zero_sub,sub_zero,Complex.ofReal_one,Complex.ofReal_zero,
      one_mul] at hParts
    rw [hParts]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp [hpi,Complex.I_ne_zero,hn']

/-- The fixed quadratic Fourier symbol of the second derivative follows
from two applications of the unit-period formula. -/
theorem unit_fourierCoeff_second_derivative (u v w : ℝ → ℂ)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (hw : Continuous w) (hU : u 1 = u 0) (hV : v 1 = v 0) (n : ℤ) :
    fourierCoeffOn unitInterval_pos w n =
      -((2 * Real.pi * (n : ℂ)) ^ 2) * fourierCoeffOn unitInterval_pos u n := by
  have hvC : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  rw [unit_fourierCoeff_derivative v w hv hw hV n,
    unit_fourierCoeff_derivative u v hu hvC hU n]
  calc
    _ = (2 * Real.pi * (n : ℂ)) ^ 2 * I ^ 2 * fourierCoeffOn unitInterval_pos u n := by ring
    _ = _ := by rw [Complex.I_sq]; ring

end WP.V5.Spectral.SchulzeExact
