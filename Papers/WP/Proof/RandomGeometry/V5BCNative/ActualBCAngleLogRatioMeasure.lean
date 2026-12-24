import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAngleChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Basis.Fin

/-! The actual cubic angle measure becomes ordinary Lebesgue measure
on the image in the two original log-lambda ratios. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Real ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem bc_angle_sine_cosine_law (a b : ℝ) :
    Real.sin (a + b)^2 + Real.sin b^2 - Real.sin a^2 =
      2 * Real.sin (a + b) * Real.sin b * Real.cos a := by
  rw [Real.sin_add]
  linear_combination Real.sin a^2 * Real.sin_sq_add_cos_sq b -
    Real.sin b^2 * Real.sin_sq_add_cos_sq a

private theorem bc_angle_cosine_of_ratios (a b : ℝ) (hs : Real.sin (a + b) ≠ 0) :
    let r := Real.sin a / Real.sin (a + b)
    let t := Real.sin b / Real.sin (a + b)
    1 + t^2 - r^2 = 2 * t * Real.cos a := by
  dsimp only []
  field_simp [hs]
  linear_combination bc_angle_sine_cosine_law a b

private theorem bc_angle_exponential_ratios (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
    (Real.exp (bcAngleLogLambdaRatios p).1 =
      Real.sin p.1 / Real.sin (p.1 + p.2)) ∧
    (Real.exp (bcAngleLogLambdaRatios p).2 =
      Real.sin p.2 / Real.sin (p.1 + p.2)) := by
  obtain ⟨ha,hb,hab⟩ := hp
  have h₀ := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have h₁ := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  dsimp only [bcAngleLogLambdaRatios]
  simp only [Real.exp_sub, Real.exp_log h₀, Real.exp_log h₁, Real.exp_log h₂, and_self]

/-- The two ratios recover both original strict angles. -/
theorem actual_bc_angle_log_ratios_injOn :
    InjOn bcAngleLogLambdaRatios actualBCTwoLeafOpenCell := by
  rintro ⟨a,b⟩ ⟨ha,hb,hab⟩ ⟨c,d⟩ ⟨hc,hd,hcd⟩ he
  have hA := bc_angle_exponential_ratios (a,b) ⟨ha,hb,hab⟩
  have hC := bc_angle_exponential_ratios (c,d) ⟨hc,hd,hcd⟩
  have hx := hA.1.symm.trans ((congrArg (fun p => Real.exp p.1) he).trans hC.1)
  have hy := hA.2.symm.trans ((congrArg (fun p => Real.exp p.2) he).trans hC.2)
  dsimp only at hx hy
  have hs := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  have ht := Real.sin_pos_of_pos_of_lt_pi (add_pos hc hd) hcd
  have hr₀ := bc_angle_cosine_of_ratios a b hs.ne'
  have hr₁ := bc_angle_cosine_of_ratios c d ht.ne'
  dsimp only at hr₀ hr₁
  rw [hx,hy,hr₁] at hr₀
  have hY : 2 * (Real.sin d / Real.sin (c + d)) ≠ 0 := by
    exact (mul_pos zero_lt_two (div_pos (Real.sin_pos_of_pos_of_lt_pi hd (by linarith)) ht)).ne'
  have hEq₀ := mul_left_cancel₀ hY hr₀.symm
  have hs' : Real.sin (b + a) ≠ 0 := by
    rw [add_comm b a]
    exact hs.ne'
  have ht' : Real.sin (d + c) ≠ 0 := by
    rw [add_comm d c]
    exact ht.ne'
  have hr₂ := bc_angle_cosine_of_ratios b a hs'
  have hr₃ := bc_angle_cosine_of_ratios d c ht'
  dsimp only at hr₂ hr₃
  rw [add_comm b a, hx, hy] at hr₂
  rw [add_comm d c] at hr₃
  rw [hr₃] at hr₂
  have hX : 2 * (Real.sin c / Real.sin (c + d)) ≠ 0 := by
    exact (mul_pos zero_lt_two (div_pos (Real.sin_pos_of_pos_of_lt_pi hc (by linarith)) ht)).ne'
  have hEq₁ := mul_left_cancel₀ hX hr₂.symm
  exact Prod.ext (Real.strictAntiOn_cos.injOn ⟨ha.le,by linarith⟩ ⟨hc.le,by linarith⟩ hEq₀)
    (Real.strictAntiOn_cos.injOn ⟨hb.le,by linarith⟩ ⟨hd.le,by linarith⟩ hEq₁)

/-- The determinant on the actual log-ratio derivative is one. -/
theorem actual_bc_angle_log_ratio_det (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
    LinearMap.det (bcAngleLogLambdaDerivative p).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simpa only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr,Matrix.cons_val_zero,Matrix.cons_val_one,
    ContinuousLinearMap.coe_coe,Prod.fst,Prod.snd,one_mul,mul_zero,sub_zero,mul_comm] using
    bc_angle_log_lambda_derivative_wedge p.1 p.2 hp.1 hp.2.1 hp.2.2 (1,0) (0,1)

/-- The measured Jacobian statement for the actual two-angle cell. -/
theorem actual_bc_angle_log_ratios_pushforward :
    ((volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell).map bcAngleLogLambdaRatios =
      volume.restrict (bcAngleLogLambdaRatios '' actualBCTwoLeafOpenCell) := by
  have hS : MeasurableSet actualBCTwoLeafOpenCell :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hD (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
      HasFDerivWithinAt bcAngleLogLambdaRatios (bcAngleLogLambdaDerivative p)
        actualBCTwoLeafOpenCell p :=
    (hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2).hasFDerivWithinAt
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (ℝ × ℝ))
    hS.nullMeasurableSet hD actual_bc_angle_log_ratios_injOn
  have hρ : (fun x => ENNReal.ofReal |LinearMap.det (bcAngleLogLambdaDerivative x).toLinearMap|) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell] 1 := by
    filter_upwards [ae_restrict_mem hS] with p hp
    rw [actual_bc_angle_log_ratio_det p hp]
    simp
  rw [withDensity_congr_ae hρ, withDensity_one] at h
  exact h

end WP.V5.Brownian.BC.FiniteForestGeometry
