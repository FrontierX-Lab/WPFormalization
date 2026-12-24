import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The inner beta integral in the forward Abel inversion of the literal
Huang radial kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open Set MeasureTheory

private theorem linear_abel_inner_zero (a : ℝ) (ha : 0 < a) :
    (∫ x in Ioo 0 a, (Real.sqrt x * Real.sqrt (a-x))⁻¹) = Real.pi := by
  let q := fun x : ℝ => (Real.sqrt x * Real.sqrt (a-x))⁻¹
  have hBeta := Complex.betaIntegral_scaled (1/2) (1/2) ha
  have hVal := Complex.betaIntegral_eq_Gamma_mul_div (1/2) (1/2) (by norm_num) (by norm_num)
  have hHalf : ((1:ℂ)/2 - 1) = ((-(1/2:ℝ)):ℂ) := by norm_num
  have hOne : ((1:ℂ)/2 + 1/2) = 1 := by norm_num
  have hPow : ((1:ℂ)/2 + 1/2 - 1) = 0 := by norm_num
  have hGamma : Complex.Gamma (1/2) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq,Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hOne,Complex.Gamma_one,div_one,hGamma] at hVal
  rw [hHalf,hPow,Complex.cpow_zero,one_mul,hVal,← Complex.ofReal_mul,
    ← sq,Real.sq_sqrt Real.pi_pos.le,intervalIntegral.integral_of_le ha.le,
    integral_Ioc_eq_integral_Ioo] at hBeta
  have hComplex : (∫ x in Ioo 0 a, (q x : ℂ)) = (Real.pi : ℂ) := by
    rw [← hBeta]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ a-x := sub_nonneg.mpr hx.2.le
    change (q x : ℂ) = (x:ℂ)^((-(1/2:ℝ)):ℂ) * ((a:ℂ)-(x:ℂ))^((-(1/2:ℝ)):ℂ)
    simp only [← Complex.ofReal_neg]
    rw [← Complex.ofReal_sub,← Complex.ofReal_cpow hx0,← Complex.ofReal_cpow hx1,
      ← Complex.ofReal_mul]
    congr 1
    dsimp only [q]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_neg hx0,Real.rpow_neg hx1,mul_inv_rev, mul_comm]
  rw [integral_complex_ofReal] at hComplex
  exact Complex.ofReal_injective hComplex

/-- The full unnormalized beta integral between two distinct physical
cosh coordinates equals π and is absolutely integrable. -/
theorem integral_linear_abel_inner (a b : ℝ) (hab : a < b) :
    (∫ x in Ioo a b, (Real.sqrt (x-a) * Real.sqrt (b-x))⁻¹) = Real.pi ∧
      IntegrableOn (fun x => (Real.sqrt (x-a) * Real.sqrt (b-x))⁻¹) (Ioo a b) := by
  let q := fun x : ℝ => (Real.sqrt x * Real.sqrt ((b-a)-x))⁻¹
  have hEq : (fun x : ℝ => (Real.sqrt (x-a) * Real.sqrt (b-x))⁻¹) = fun x => q (x-a) := by
    funext x
    dsimp only [q]
    rw [show b-a-(x-a) = b-x by ring]
  have hIntegral : (∫ x in Ioo a b, (Real.sqrt (x-a) * Real.sqrt (b-x))⁻¹) = Real.pi := by
    rw [hEq,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_sub_right,sub_self,intervalIntegral.integral_of_le (sub_nonneg.mpr hab.le),
      integral_Ioc_eq_integral_Ioo]
    exact linear_abel_inner_zero (b-a) (sub_pos.mpr hab)
  refine ⟨hIntegral,?_⟩
  by_contra h
  rw [integral_undef h] at hIntegral
  exact Real.pi_ne_zero hIntegral.symm

end WP.V5.AmbientSpectral
