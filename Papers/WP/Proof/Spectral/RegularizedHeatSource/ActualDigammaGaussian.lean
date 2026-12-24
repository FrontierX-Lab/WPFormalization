import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The literal parabolic digamma term is integrable against the complex
heat Gaussian throughout the open right half-plane. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat

private theorem gamma_one_re_norm_le (s : ℂ) (hs : s.re = 1) : ‖Complex.Gamma s‖ ≤ 1 := by
  rw [Complex.Gamma_eq_integral (by rw [hs]; norm_num), Complex.GammaIntegral]
  refine norm_integral_le_integral_norm _ |>.trans_eq ?_
  rw [← integral_exp_neg_Ioi_zero]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp [hs]

private theorem gamma_derivative_one_re_norm_le (s : ℂ) (hs : s.re = 1) :
    ‖deriv Complex.Gamma s‖ ≤ ∫ t : ℝ in Ioi 0, |Real.log t * Real.exp (-t)| := by
  have hPos : 0 < s.re := by rw [hs]; norm_num
  have hD := (Complex.hasDerivAt_GammaIntegral hPos).congr_of_eventuallyEq
    (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hPos] with w hw
      exact Complex.Gamma_eq_integral hw)
  rw [hD.deriv]
  refine norm_integral_le_integral_norm _ |>.trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    hs, sub_self, Real.rpow_zero, one_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem sin_im_axis_norm_le (r : ℝ) :
    ‖Complex.sin ((r : ℂ) * Complex.I)‖ ≤ Real.exp |r| := by
  rw [Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sinh,
    Complex.norm_real, Real.norm_eq_abs, Real.abs_sinh, Real.sinh_eq]
  have h₁ := Real.exp_pos (-|r|)
  have h₂ := Real.exp_pos |r|
  linarith

private theorem gamma_one_plus_imaginary_ne_zero (r : ℝ) :
    Complex.Gamma (1 + (r : ℂ) * Complex.I) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n h
  have hh := congrArg Complex.re h
  simp at hh
  linarith only [hh, Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_one_plus_imaginary_inv_tail_bound (r : ℝ) (hr : 1 ≤ |r|) :
    ‖Complex.Gamma (1 + (r : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp (Real.pi * |r|) / Real.pi := by
  let u := (r : ℂ) * Complex.I
  have hr₀ : r ≠ 0 := fun he => by rw [he,abs_zero] at hr; linarith
  have hu₀ : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀) Complex.I_ne_zero
  have huN : ‖u‖ = |r| := by simp [u, Real.norm_eq_abs]
  have hMinusRe : (1 - u).re = 1 := by simp [u, Complex.mul_re]
  have hΓu : Complex.Gamma u ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n h
    apply hr₀
    have he := congrArg Complex.im h
    simpa [u, Complex.mul_im] using he
  have hΓv : Complex.Gamma (1-u) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n h
    have he := congrArg Complex.re h
    rw [hMinusRe] at he
    simp at he
    linarith only [he, Nat.cast_nonneg (α := ℝ) n]
  have hRef := Complex.Gamma_mul_Gamma_one_sub u
  have hSin : Complex.sin ((Real.pi : ℂ) * u) ≠ 0 := by
    intro h
    rw [h, div_zero] at hRef
    exact (mul_ne_zero hΓu hΓv) hRef
  have he : Complex.Gamma (1 + u) * Complex.Gamma (1-u) * Complex.sin ((Real.pi : ℂ)*u) =
      (Real.pi : ℂ) * u := by
    rw [add_comm 1 u, Complex.Gamma_add_one u hu₀, mul_assoc u, hRef, mul_assoc,
      div_mul_cancel₀ _ hSin, mul_comm]
  have hRead := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, huN] at hRead
  have hΓ := gamma_one_re_norm_le (1-u) hMinusRe
  have hA : 0 < ‖Complex.Gamma (1 + u)‖ := norm_pos_iff.mpr (gamma_one_plus_imaginary_ne_zero r)
  have hSinBound : ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.exp (Real.pi * |r|) := by
    change ‖Complex.sin ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))‖ ≤ _
    rw [← mul_assoc, ← Complex.ofReal_mul]
    simpa only [abs_mul, abs_of_pos Real.pi_pos] using sin_im_axis_norm_le (Real.pi*r)
  have hπ : Real.pi ≤ ‖Complex.Gamma (1+u)‖ * Real.exp (Real.pi * |r|) := calc
    Real.pi ≤ Real.pi * |r| := le_mul_of_one_le_right Real.pi_pos.le hr
    _ = ‖Complex.Gamma (1+u)‖ * ‖Complex.Gamma (1-u)‖ * ‖Complex.sin ((Real.pi : ℂ)*u)‖ := hRead.symm
    _ ≤ ‖Complex.Gamma (1+u)‖ * Real.exp (Real.pi * |r|) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact (mul_le_of_le_one_left (norm_nonneg _) hΓ).trans hSinBound
  apply (le_div_iff₀ Real.pi_pos).mpr
  calc
    ‖Complex.Gamma (1 + u)‖⁻¹ * Real.pi ≤
        ‖Complex.Gamma (1 + u)‖⁻¹ * (‖Complex.Gamma (1+u)‖ * Real.exp (Real.pi * |r|)) :=
      mul_le_mul_of_nonneg_left hπ (inv_nonneg.mpr hA.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

private theorem continuous_gamma_one_plus_imaginary : Continuous (fun r : ℝ => Complex.Gamma (1 + (r : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply ContinuousAt.comp (f := fun r : ℝ => 1 + (r : ℂ) * Complex.I)
    (Complex.continuousAt_Gamma _ ?_) (by fun_prop)
  intro n h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he
  linarith only [he, Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_one_plus_imaginary_inv_exponential_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, ‖Complex.Gamma (1 + (r : ℂ) * Complex.I)‖⁻¹ ≤
      A * Real.exp (Real.pi * |r|) := by
  let f (r : ℝ) := ‖Complex.Gamma (1 + (r : ℂ) * Complex.I)‖⁻¹
  have hf : Continuous f := continuous_gamma_one_plus_imaginary.norm.inv₀
    (fun r => norm_ne_zero_iff.mpr (gamma_one_plus_imaginary_ne_zero r))
  have hCore : (Icc (-1 : ℝ) 1).Nonempty := ⟨0,by norm_num⟩
  obtain ⟨r₀, hr₀, hMax⟩ := isCompact_Icc.exists_isMaxOn hCore hf.continuousOn
  let A := max (max (f r₀) Real.pi⁻¹) 1
  refine ⟨A, zero_lt_one.trans_le (le_max_right _ _), fun r => ?_⟩
  by_cases h : 1 ≤ |r|
  · exact (gamma_one_plus_imaginary_inv_tail_bound r h).trans (by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)
  · have hR : r ∈ Icc (-1 : ℝ) 1 := (abs_le.mp (lt_of_not_ge h).le)
    have hLe : f r ≤ A := (hMax hR).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact hLe.trans (le_mul_of_one_le_right ((zero_lt_one.trans_le (le_max_right _ _)).le)
      (Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))))

/-- Absolute convergence of the actual digamma/log-two term in the original
Selberg regularized heat target at every positive real-part time. -/
theorem actual_selberg_digamma_heat_integrable (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun r : ℝ => Complex.exp (-z * ((1 / 4 : ℂ) + (r : ℂ)^2)) *
      (((deriv Complex.Gamma (1 + (r : ℂ)*Complex.I) /
        Complex.Gamma (1 + (r : ℂ)*Complex.I)).re + Real.log 2 : ℝ) : ℂ)) := by
  let a := z.re
  let L := ∫ t : ℝ in Ioi 0, |Real.log t * Real.exp (-t)|
  have hL : 0 ≤ L := integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨A, hA, hΓ⟩ := gamma_one_plus_imaginary_inv_exponential_bound
  let C := (L * A + |Real.log 2|) * Real.exp (Real.pi ^ 2 / (2*a))
  have hInt : Integrable (fun r : ℝ => C * Real.exp (-(a/2)*r^2)) :=
    (integrable_exp_neg_mul_sq (half_pos hz)).const_mul C
  refine hInt.mono' ?_ (ae_of_all _ (fun r => ?_))
  · have hLine : Continuous (fun r : ℝ => 1 + (r : ℂ) * Complex.I) := by fun_prop
    have hDG := (measurable_deriv Complex.Gamma).comp hLine.measurable
    have hq := hDG.div continuous_gamma_one_plus_imaginary.measurable
    have hHeat : Measurable (fun r : ℝ => Complex.exp (-z * ((1/4 : ℂ) + (r : ℂ)^2))) :=
      (show Continuous _ by fun_prop).measurable
    have hDensity : Measurable (fun r : ℝ => (((deriv Complex.Gamma (1 + (r : ℂ)*Complex.I) /
        Complex.Gamma (1 + (r : ℂ)*Complex.I)).re + Real.log 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((Complex.continuous_re.measurable.comp hq).add_const _)
    exact (hHeat.mul hDensity).aestronglyMeasurable
  · let w := 1 + (r : ℂ) * Complex.I
    have hD : ‖deriv Complex.Gamma w‖ ≤ L := gamma_derivative_one_re_norm_le w (by simp [w,Complex.mul_re])
    have hψ : |(deriv Complex.Gamma w / Complex.Gamma w).re + Real.log 2| ≤
        (L*A + |Real.log 2|) * Real.exp (Real.pi*|r|) := by
      calc
        _ ≤ |(deriv Complex.Gamma w / Complex.Gamma w).re| + |Real.log 2| := abs_add_le _ _
        _ ≤ ‖deriv Complex.Gamma w / Complex.Gamma w‖ + |Real.log 2| :=
          add_le_add (Complex.abs_re_le_norm _) le_rfl
        _ ≤ L * (A * Real.exp (Real.pi*|r|)) + |Real.log 2| := by
          rw [norm_div, div_eq_mul_inv]
          exact add_le_add (mul_le_mul hD (hΓ r) (inv_nonneg.mpr (norm_nonneg _)) hL) le_rfl
        _ ≤ (L*A + |Real.log 2|) * Real.exp (Real.pi*|r|) := by
          rw [add_mul, mul_assoc]
          exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
            (mul_nonneg Real.pi_pos.le (abs_nonneg _))))
    have hExponent : Real.pi * |r| ≤ a/2 * r^2 + Real.pi^2 / (2*a) := by
      have hSq := sq_nonneg (a * |r| - Real.pi)
      rw [show r^2 = |r|^2 by rw [sq_abs]]
      have he : Real.pi * |r| - a/2 * |r|^2 ≤ Real.pi^2 / (2*a) := by
        apply (le_div_iff₀ (show 0 < 2*a from mul_pos (by norm_num) hz)).mpr
        nlinarith only [hSq]
      linarith only [he]
    rw [norm_mul, spectral_heat_norm, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ Real.exp (-a * (1/4 + r^2)) * ((L*A + |Real.log 2|) * Real.exp (Real.pi*|r|)) :=
        mul_le_mul_of_nonneg_left hψ (Real.exp_pos _).le
      _ = (L*A + |Real.log 2|) * Real.exp (-a * (1/4 + r^2) + Real.pi*|r|) := by
        rw [Real.exp_add]; ring
      _ ≤ (L*A + |Real.log 2|) * Real.exp (Real.pi^2/(2*a) + -(a/2)*r^2) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith only [hExponent, hz]
      _ = _ := by simp only [Real.exp_add, C, mul_assoc]

end WP.V5.Stage1.RegularizedHeat
