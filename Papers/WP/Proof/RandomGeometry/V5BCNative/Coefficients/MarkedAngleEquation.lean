import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedVolterra

/-! The literal angle-Volterra differential equation and source boundary
condition are consequences of the proved Bessel convolution, not assumptions. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set MeasureTheory

lemma markedAngle_hasDerivAt (y:ℂ) (θ:ℝ) :
    HasDerivAt (fun t:ℝ=>markedEntire t y)
      (-2*(θ:ℂ)*y^2*iteratedDeriv 3 WP.X ((θ:ℂ)^2*y)) θ := by
  have hco:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) θ := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id θ).ofReal_comp
  have ha:HasDerivAt (fun t:ℝ=>(t:ℂ)^2*y) (2*(θ:ℂ)*y) θ := by
    convert (hco.pow 2).mul_const y using 1; norm_num
  have hD:HasDerivAt (iteratedDeriv 2 WP.X)
      (iteratedDeriv 3 WP.X ((θ:ℂ)^2*y)) ((θ:ℂ)^2*y) := by
    simpa only [←iteratedDeriv_succ] using
      (iteratedDeriv_X_differentiable 2 ((θ:ℂ)^2*y)).hasDerivAt
  have hd:=(hD.scomp θ ha).const_mul (-y)
  simp only [Function.comp_apply] at hd
  convert hd using 1
  · funext t
    unfold markedEntire
    rfl
  · simp only [smul_eq_mul]
    ring

lemma markedAngle_derivative_continuous (y:ℂ) :
    Continuous (fun t:ℝ=>-2*(t:ℂ)*y^2*iteratedDeriv 3 WP.X ((t:ℂ)^2*y)) := by
  have hX:Continuous (iteratedDeriv 3 WP.X):=(iteratedDeriv_X_differentiable 3).continuous
  fun_prop

lemma actual_marked_angle_integral_equation (y:ℂ) (θ:ℝ) (hθ:θ ∈ Icc 0 Real.pi) :
    markedEntire θ y=scaledInverseMap y+
      ∫ u:ℝ in θ..Real.pi,∫ t:ℝ in 0..u,markedEntire t y*markedEntire (u-t) y := by
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_:u ∈ uIcc θ Real.pi)=>markedAngle_hasDerivAt y u)
    ((markedAngle_derivative_continuous y).intervalIntegrable θ Real.pi)
  have hcv:(∫ u:ℝ in θ..Real.pi,∫ t:ℝ in 0..u,markedEntire t y*markedEntire (u-t) y)=
      -(∫ u:ℝ in θ..Real.pi,-2*(u:ℂ)*y^2*iteratedDeriv 3 WP.X ((u:ℂ)^2*y)) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hθ.2] at hu
    dsimp only
    rw [actual_marked_volterra_convolution y u (hθ.1.trans hu.1)]
    ring
  rw [hcv,he,markedEntire_pi_eq_inverseMap]
  ring

end WP.V5.Brownian.BC.CoefficientRoot
