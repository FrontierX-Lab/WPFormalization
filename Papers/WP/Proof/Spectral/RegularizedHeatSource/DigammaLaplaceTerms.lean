import Papers.WP.Proof.Spectral.RegularizedHeatSource.DigammaEulerSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Positive Laplace terms for the literal Gamma logarithmic derivative
on the scattering line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- Each difference of reciprocal terms in the Euler representation is
the integral of the corresponding positive Laplace term. -/
theorem real_digamma_reciprocal_difference_integral
    (r k : ℝ) (hk : 0<k) :
    IntegrableOn (fun t : ℝ => Real.exp (-k*t)*(1-Real.cos (r*t))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), Real.exp (-k*t)*(1-Real.cos (r*t))) =
      k⁻¹ - (((k:ℂ)+Complex.I*(r:ℂ))⁻¹).re := by
  let z := (k:ℂ)+Complex.I*(r:ℂ)
  have hz : (-z).re<0 := by simpa [z,Complex.mul_re] using neg_neg_of_pos hk
  have hc := integrableOn_exp_mul_complex_Ioi hz 0
  have hr := integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0
  have hrC : IntegrableOn (fun t : ℝ => (Complex.exp (-z*(t:ℂ))).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp hc
  have hRow (t : ℝ) : (Complex.exp (-z*(t:ℂ))).re =
      Real.exp (-k*t)*Real.cos (r*t) := by
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,z,neg_mul]
  have hEq : (fun t : ℝ => Real.exp (-k*t)*(1-Real.cos (r*t))) =
      fun t => Real.exp (-k*t)-(Complex.exp (-z*(t:ℂ))).re := by
    funext t
    rw [hRow,mul_sub,mul_one]
  rw [hEq]
  refine ⟨hr.sub hrC,?_⟩
  rw [integral_sub hr hrC,integral_exp_mul_Ioi (neg_neg_of_pos hk) 0,
    show (∫ t in Ioi (0:ℝ), (Complex.exp (-z*(t:ℂ))).re) =
      (∫ t in Ioi (0:ℝ), Complex.exp (-z*(t:ℂ))).re from
      (Complex.reCLM.integral_comp_comm hc),
    integral_exp_mul_complex_Ioi hz 0]
  change -(Real.exp (-k*0))/(-k) - (-Complex.exp (-z*(0:ℝ))/(-z)).re = k⁻¹-(z⁻¹).re
  simp [div_eq_mul_inv]

/-- The finite real reciprocal differences converge to ψ(1+ir) plus
the Euler constant, with the same index as the actual Gamma approximants. -/
theorem tendsto_real_digamma_positive_reciprocal_differences (r : ℝ) :
    Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range (n+1),
        (((j:ℝ)+1)⁻¹-(((((j:ℝ)+1:ℝ):ℂ)+Complex.I*(r:ℂ))⁻¹).re))
      atTop (𝓝 ((Complex.digamma (1+Complex.I*(r:ℂ))).re + Real.eulerMascheroniConstant)) := by
  let z := (1:ℂ)+Complex.I*(r:ℂ)
  have hz : 0<z.re := by simp [z,Complex.mul_re]
  have hD := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_original_digamma_reciprocal_sum z hz)
  have hH := Real.tendsto_harmonic_sub_log.comp
    (show Tendsto (fun n : ℕ => n+1) atTop atTop from tendsto_add_atTop_nat 1)
  have hShift : Tendsto (fun n : ℕ => Real.log (n+1:ℕ) - Real.log (n:ℝ))
      atTop (𝓝 0) := by
    have hT : Tendsto (fun n : ℕ => 1+(n:ℝ)⁻¹) atTop (𝓝 (1:ℝ)) := by
      simpa only [add_zero,Function.comp_apply] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
    have he := Real.continuousAt_log one_ne_zero |>.tendsto.comp hT
    rw [Real.log_one] at he
    apply he.congr'
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    have hN : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn
    change Real.log (1+(n:ℝ)⁻¹)=_
    rw [show 1+(n:ℝ)⁻¹=((n+1:ℕ):ℝ)/(n:ℝ) by push_cast; field_simp]
    exact Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hN
  have h := (hD.add hH).add hShift
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    change ((Real.log (n:ℝ):ℂ) - ∑ j ∈ Finset.range (n+1), (z+(j:ℂ))⁻¹).re +
        ((harmonic (n+1):ℝ) - Real.log (n+1:ℕ)) +
        (Real.log (n+1:ℕ) - Real.log (n:ℝ)) =
        ∑ j ∈ Finset.range (n+1),
          (((j:ℝ)+1)⁻¹-(((((j:ℝ)+1:ℝ):ℂ)+Complex.I*(r:ℂ))⁻¹).re)
    have he (j : ℕ) : z+(j:ℂ)=((((j:ℝ)+1:ℝ):ℂ)+Complex.I*(r:ℂ)) := by
      simp only [z,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
      ring
    have hHar : (harmonic (n+1):ℝ) =
      ∑ j ∈ Finset.range (n+1), ((j:ℝ)+1)⁻¹ := by simp [harmonic]
    rw [Complex.sub_re,Complex.ofReal_re,Complex.re_sum,Finset.sum_sub_distrib,hHar]
    simp only [he]
    ring

end WP.V5.Stage1.RegularizedHeat
