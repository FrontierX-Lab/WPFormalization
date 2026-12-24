import Papers.WP.Proof.Spectral.RegularizedHeatSource.PolynomialMassHeat
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Polynomial variation on symmetric real windows implies Gaussian
integrability of a nonnegative continuous phase. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Stage1.RegularizedHeat

/-- A bound on the accumulated nonnegative phase suffices for absolute
positive-time heat, including the original continuous threshold shift. -/
theorem gaussian_phase_integrable_of_window_mass (S : ℝ → ℝ) (hS : Continuous S)
    (hS₀ : ∀ r, 0 ≤ S r) (C : ℝ) (d : ℕ)
    (hMass : ∀ n : ℕ, (∫ r in Icc (-((n : ℝ)+1)) ((n : ℝ)+1), S r) ≤ C*((n : ℝ)+1)^d)
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun r : ℝ => Real.exp (-t*((1/4 : ℝ)+r^2))*S r) := by
  let v (r : ℝ) := ENNReal.ofReal (S r)
  have hv : Measurable v := hS.measurable.ennreal_ofReal
  let μ := (volume : Measure ℝ).withDensity v
  let e (r : ℝ) := r^2
  have he : Measurable e := by fun_prop
  let ν := μ.map e
  have hNeg : ν (Iio 0) = 0 := by
    rw [Measure.map_apply he measurableSet_Iio]
    have hE : e ⁻¹' Iio 0 = ∅ := by
      ext r
      simp only [mem_preimage,mem_Iio,mem_empty_iff_false,e,iff_false,not_lt]
      exact sq_nonneg r
    rw [hE,measure_empty]
  have hWin (n : ℕ) : ν (Icc 0 ((n : ℝ)+1)) ≤ ENNReal.ofReal (C*((n : ℝ)+1)^d) := by
    let R := (n : ℝ)+1
    have hR : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hSet : e ⁻¹' Icc 0 R ⊆ Icc (-R) R := by
      intro r hr
      have hQ : r^2 ≤ R := hr.2
      have hR₂ : R ≤ R^2 := by nlinarith [mul_le_mul_of_nonneg_right hR (zero_le_one.trans hR)]
      have hAbs := (sq_le_sq₀ (abs_nonneg r) (zero_le_one.trans hR)).mp (by rw [sq_abs]; exact hQ.trans hR₂)
      exact abs_le.mp hAbs
    rw [Measure.map_apply he measurableSet_Icc]
    refine (measure_mono hSet).trans ?_
    have hI : IntegrableOn S (Icc (-R) R) :=
      hS.continuousOn.integrableOn_compact isCompact_Icc
    rw [withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hS₀)]
    exact ENNReal.ofReal_le_ofReal (hMass n)
  have hHeat := heat_integrable_of_polynomial_mass ν hNeg C d hWin (t : ℂ) (by simpa using ht)
  have hPull := hHeat.comp_aemeasurable he.aemeasurable
  have hNorm : Integrable (fun r : ℝ => Real.exp (-t*r^2)) μ := by
    apply hPull.norm.congr
    apply ae_of_all
    intro r
    change ‖Complex.exp (-(t : ℂ) * (r^2 : ℝ))‖ = _
    simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
  have hW := (integrable_withDensity_iff_integrable_smul' hv
    (ae_of_all _ fun r => (ENNReal.ofReal_lt_top (r := S r)))).mp hNorm
  have hReal : Integrable (fun r : ℝ => Real.exp (-t*r^2)*S r) := by
    apply hW.congr
    apply ae_of_all
    intro r
    change (ENNReal.ofReal (S r)).toReal • Real.exp (-t*r^2) = _
    rw [ENNReal.toReal_ofReal (hS₀ r),smul_eq_mul,mul_comm]
  apply (hReal.const_mul (Real.exp (-t*(1/4 : ℝ)))).congr
  apply ae_of_all
  intro r
  change Real.exp (-t*(1/4 : ℝ))*(Real.exp (-t*r^2)*S r) = _
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end WP.V5.Stage1.RegularizedHeat
