import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The original cubic angle variables have unit Jacobian for the two
logarithmic side ratios that occur in the decorated triangle form. -/

noncomputable section
set_option autoImplicit false

open scoped Real

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem bc_angle_cotangent_identity (a b : ℝ)
    (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) (hab : Real.sin (a + b) ≠ 0) :
    Real.cot a * Real.cot b - Real.cot (a + b) * (Real.cot a + Real.cot b) = 1 := by
  simp only [Real.cot_eq_cos_div_sin]
  field_simp [ha,hb,hab]
  rw [Real.sin_add, Real.cos_add]
  ring

/-- The actual side ratios with the incoming lambda length cancelled. -/
def bcAngleLogLambdaRatios (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.log (Real.sin p.1) - Real.log (Real.sin (p.1 + p.2)),
    Real.log (Real.sin p.2) - Real.log (Real.sin (p.1 + p.2)))

theorem bc_angle_log_lambda_ratios_readout (a b L : ℝ)
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) :
    bcAngleLogLambdaRatios (a,b) =
      (Real.log (L * Real.sin a / Real.sin (a + b)) - Real.log L,
        Real.log (L * Real.sin b / Real.sin (a + b)) - Real.log L) := by
  have h₀ := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have h₁ := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  unfold bcAngleLogLambdaRatios
  congr 1
  · rw [Real.log_div (mul_ne_zero hL.ne' h₀.ne') h₂.ne', Real.log_mul hL.ne' h₀.ne']
    ring
  · rw [Real.log_div (mul_ne_zero hL.ne' h₁.ne') h₂.ne', Real.log_mul hL.ne' h₁.ne']
    ring

/-- The differential in the original two positive corner complements. -/
def bcAngleLogLambdaDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  let c := Real.cot (p.1 + p.2)
  ((Real.cot p.1) • F - c • (F + S)).prod ((Real.cot p.2) • S - c • (F + S))

private theorem bc_hasFDerivAt_log_sin (p : ℝ × ℝ) (f : (ℝ × ℝ) →L[ℝ] ℝ)
    (h : Real.sin (f p) ≠ 0) :
    HasFDerivAt (fun x => Real.log (Real.sin (f x))) ((Real.cot (f p)) • f) p := by
  have hd := (Real.hasDerivAt_log h).comp (f p) (Real.hasDerivAt_sin (f p))
  simpa only [Function.comp_def, Real.cot_eq_cos_div_sin, div_eq_mul_inv, mul_comm] using
    hd.comp_hasFDerivAt p f.hasFDerivAt

/-- The derivative is computed on the whole strict cubic angle cell. -/
theorem hasFDerivAt_bc_angle_log_lambda_ratios (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) :
    HasFDerivAt bcAngleLogLambdaRatios (bcAngleLogLambdaDerivative (a,b)) (a,b) := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₀ : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have h₁ : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb (by linarith)).ne'
  have h₂ : Real.sin (a+b) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab).ne'
  have hF := bc_hasFDerivAt_log_sin (a,b) F h₀
  have hS := bc_hasFDerivAt_log_sin (a,b) S h₁
  have hA := bc_hasFDerivAt_log_sin (a,b) (F+S) h₂
  exact (hF.sub hA).prodMk (hS.sub hA)

/-- The log-ratio differential preserves the oriented two-dimensional
coordinate form. This is the actual local angle-cell Jacobian. -/
theorem bc_angle_log_lambda_derivative_wedge (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < Real.pi) (u v : ℝ × ℝ) :
    let D := bcAngleLogLambdaDerivative (a,b)
    (D u).1 * (D v).2 - (D v).1 * (D u).2 = u.1 * v.2 - v.1 * u.2 := by
  dsimp only [bcAngleLogLambdaDerivative]
  simp only [ContinuousLinearMap.prod_apply,sub_apply,smul_apply,add_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul]
  have h₀ : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have h₁ : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb (by linarith)).ne'
  have h₂ : Real.sin (a+b) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab).ne'
  have h := bc_angle_cotangent_identity a b h₀ h₁ h₂
  linear_combination (u.1 * v.2 - v.1 * u.2) * h

/-- The cyclic triangle form cancels the common logarithmic scale.
In particular the same formula vanishes on a triangle whose side
functions identify two sides. -/
theorem bc_lambda_cyclic_wedge_eq_ratio_wedge
    (a b c d e f : ℝ) :
    (a * e - b * d) + (b * f - c * e) + (c * d - a * f) =
      (b - a) * (f - d) - (c - a) * (e - d) := by ring

end WP.V5.Brownian.BC.FiniteForestGeometry
