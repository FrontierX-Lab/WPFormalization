import Papers.WP.Proof.Statements.V5.CoefficientsWindows.ScalarDefinitions
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! The exact derivative at zero of the geometric Mellin normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.RegularizedHeat

open WP.Task2.CoefficientsWindows

/-- The actual reciprocal-Gamma correction at zero contributes the
original Euler–Mascheroni term for the one removed constant mode. -/
theorem orbital_mellin_hasDerivAt_zero (J : ℂ → ℂ) (hJ : DifferentiableAt ℂ J 0) :
    HasDerivAt (fun w : ℂ => (w*J w-1)/Complex.Gamma (1+w))
      (J 0-(Real.eulerMascheroniConstant:ℂ)) 0 := by
  have hG : HasDerivAt (fun w : ℂ => Complex.Gamma (1+w))
      (-(Real.eulerMascheroniConstant:ℂ)) 0 := by
    have hBase : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant:ℂ))
        ((fun w : ℂ => 1+w) 0) := by
      simpa only [add_zero] using Complex.hasDerivAt_Gamma_one
    have h := hBase.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add 1)
    simpa only [mul_one,Function.comp_def] using h
  have hnum : HasDerivAt (fun w : ℂ => w*J w-1) (J 0) 0 := by
    simpa only [Pi.mul_apply,one_mul,zero_mul,add_zero] using
      ((hasDerivAt_id' (0:ℂ)).mul hJ.hasDerivAt).sub_const 1
  have he : Complex.Gamma (1+(0:ℂ)) ≠ 0 := by norm_num [Complex.Gamma_one]
  have h := hnum.fun_div hG he
  simpa only [add_zero,Complex.Gamma_one,mul_one,zero_mul,zero_sub,neg_mul,one_mul,neg_neg,one_pow,
    div_one] using h

/-- The derivative of the actual continuation formula has the literal
area and Euler constant normalization from Appendix V.5. -/
theorem geometric_mellin_derivative_normalization
    (J plane : ℂ → ℂ) (hJ : DifferentiableAt ℂ J 0) (hPlane : DifferentiableAt ℂ plane 0)
    (hDensity : -(deriv plane 0).re = hyperbolicPlaneDeterminantDensity) (area : ℝ) :
    -(deriv (fun w : ℂ => (area:ℂ)*plane w+(w*J w-1)/Complex.Gamma (1+w)) 0).re =
      area*hyperbolicPlaneDeterminantDensity+Real.eulerMascheroniConstant-(J 0).re := by
  have h := (hPlane.hasDerivAt.const_mul (area:ℂ)).add (orbital_mellin_hasDerivAt_zero J hJ)
  have hh : deriv (fun w : ℂ => (area:ℂ)*plane w+(w*J w-1)/Complex.Gamma (1+w)) 0 =
      (area:ℂ)*deriv plane 0+(J 0-(Real.eulerMascheroniConstant:ℂ)) := h.deriv
  rw [hh,Complex.add_re,Complex.mul_re,Complex.sub_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [←hDensity]
  ring

end WP.V5.Stage1.RegularizedHeat
