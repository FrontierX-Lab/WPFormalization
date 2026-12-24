import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ConformalLaplacian
import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Set
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

/-- The literal complex expression of the existing actual SL action. -/
def mobiusExpression (g : SL(2,ℝ)) (z : ℂ) : ℂ :=
  ((g 0 0:ℂ)*z+(g 0 1:ℂ))/((g 1 0:ℂ)*z+(g 1 1:ℂ))

theorem mobiusExpression_coe (g : SL(2,ℝ)) (z : ℍ) :
    mobiusExpression g (z:ℂ)=(g • z:ℍ) :=
  (UpperHalfPlane.coe_specialLinearGroup_apply g z).symm

theorem mobius_denominator_ne_zero (g : SL(2,ℝ)) (z : ℍ) :
    (g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ) ≠ 0 := by
  have hh := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
  exact hh

theorem mobiusExpression_analytic (g : SL(2,ℝ)) (z : ℍ) :
    AnalyticAt ℂ (mobiusExpression g) (z:ℂ) := by
  delta mobiusExpression
  fun_prop (disch := exact mobius_denominator_ne_zero g z)

theorem mobiusExpression_hasDerivAt (g : SL(2,ℝ)) (z : ℍ) :
    HasDerivAt (mobiusExpression g)
      (1/((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ))^2) (z:ℂ) := by
  have hn : HasDerivAt (fun w : ℂ => (g 0 0:ℂ)*w+(g 0 1:ℂ)) (g 0 0:ℂ) (z:ℂ) := by
    simpa only [mul_one] using! ((hasDerivAt_id (z:ℂ)).const_mul (g 0 0:ℂ)).add_const (g 0 1:ℂ)
  have hd : HasDerivAt (fun w : ℂ => (g 1 0:ℂ)*w+(g 1 1:ℂ)) (g 1 0:ℂ) (z:ℂ) := by
    simpa only [mul_one] using! ((hasDerivAt_id (z:ℂ)).const_mul (g 1 0:ℂ)).add_const (g 1 1:ℂ)
  have hdetR : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hdet : (g 0 0:ℂ)*(g 1 1:ℂ)-(g 0 1:ℂ)*(g 1 0:ℂ)=1 := by
    exact_mod_cast hdetR
  have hnum : (g 0 0:ℂ)*((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ))-
      ((g 0 0:ℂ)*(z:ℂ)+(g 0 1:ℂ))*(g 1 0:ℂ)=1 := by
    calc
      _ = (g 0 0:ℂ)*(g 1 1:ℂ)-(g 0 1:ℂ)*(g 1 0:ℂ) := by ring
      _ = 1 := hdet
  simpa only [hnum] using! hn.div hd (mobius_denominator_ne_zero g z)

theorem mobius_height_derivative (g : SL(2,ℝ)) (z : ℍ) :
    z.im^2 * Complex.normSq (deriv (mobiusExpression g) (z:ℂ))=(g • z).im^2 := by
  have him : (g • z).im=z.im/Complex.normSq ((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)) := by
    simpa using! z.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g)
  rw [(mobiusExpression_hasDerivAt g z).deriv,Complex.normSq_div,map_pow,map_one,him]
  simp only [div_pow,one_div]
  ring

/-- Exact coordinate invariance of the positive hyperbolic differential
expression. It follows from the proved conformal chain rule and the actual
height transformation, not from a stipulated operator-equivariance field. -/
theorem positive_hyperbolic_pullback (F : ℂ → ℂ) (g : SL(2,ℝ)) (z : ℍ)
    (hF : ContDiffAt ℝ 2 F (g • z:ℍ)) :
    -((z.im^2:ℝ):ℂ)*Laplacian.laplacian (F ∘ mobiusExpression g) (z:ℂ) =
      -(((g • z).im^2:ℝ):ℂ)*Laplacian.laplacian F (g • z:ℍ) := by
  have hf : ContDiffAt ℝ 2 F (mobiusExpression g (z:ℂ)) := by
    rw [mobiusExpression_coe]
    exact hF
  rw [laplacian_comp_analytic F (mobiusExpression g) (z:ℂ) hf (mobiusExpression_analytic g z),
    mobiusExpression_coe]
  rw [Complex.real_smul]
  have hh := congrArg (fun x : ℝ => (x:ℂ)) (mobius_height_derivative g z)
  simp only [Complex.ofReal_mul] at hh
  rw [←hh]
  ring

end WP.V5.Stage1.MarkedQuotientTransport
