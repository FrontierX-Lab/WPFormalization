import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ParameterMixedConvolution

/-! The literal mixed convolution of the actual native critical functions. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set Filter MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma parameter_mixed_convolution (y:ℂ) (θ:ℝ) (hθ:0≤θ) :
    (∫ t:ℝ in 0..θ,markedEntire t y*deriv X (((θ-t:ℝ):ℂ)^2*y))=
      (θ:ℂ)*markedEntire θ y := by
  have hc:Continuous (fun t:ℝ=>markedEntire t y*deriv X (((θ-t:ℝ):ℂ)^2*y)) := by
    have hX1:Continuous (deriv X):=by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_X_differentiable 1).continuous
    have hX2:Continuous (iteratedDeriv 2 X):=(iteratedDeriv_X_differentiable 2).continuous
    dsimp only [markedEntire]
    fun_prop
  have hs:(∫ t:ℝ in 0..θ,deriv X ((t:ℂ)^2*y)*markedEntire (θ-t) y)=
      (∫ t:ℝ in 0..θ,markedEntire t y*deriv X (((θ-t:ℝ):ℂ)^2*y)) := by
    have he:=intervalIntegral.integral_comp_sub_left
      (fun t:ℝ=>markedEntire t y*deriv X (((θ-t:ℝ):ℂ)^2*y)) θ (a:=0) (b:=θ)
    simp only [sub_self,sub_zero] at he
    rw [←he]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show θ-(θ-t)=t by ring]
    exact mul_comm _ _
  have hm:=mixed_parameter_convolution y θ hθ
  have hc':Continuous (fun t:ℝ=>deriv X ((t:ℂ)^2*y)*markedEntire (θ-t) y) := by
    have he:(fun t:ℝ=>deriv X ((t:ℂ)^2*y)*markedEntire (θ-t) y)=
      (fun t:ℝ=>markedEntire (θ-t) y*deriv X (((θ-(θ-t):ℝ):ℂ)^2*y)):=by
      funext t
      rw [show θ-(θ-t)=t by ring]
      exact mul_comm _ _
    rw [he]
    exact hc.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hc'.intervalIntegrable 0 θ) (hc.intervalIntegrable 0 θ),hs] at hm
  linear_combination (1/2:ℂ)*hm

lemma actual_H_trace (θ:ℝ) :
    deriv X ((θ:ℂ)^2*(WP.V5.BC.criticalZ:ℂ))=(H θ:ℂ) := by
  rw [←(markedEntire_hasDerivAt θ (WP.V5.BC.criticalZ:ℂ)).deriv,
    markedEntire_critical_deriv,criticalH_eq_native]

lemma actual_Fcrit_H_convolution (θ:ℝ) (hθ:0≤θ) :
    (∫ t:ℝ in 0..θ,Fcrit t*H (θ-t))=θ*Fcrit θ := by
  have hm:=parameter_mixed_convolution (WP.V5.BC.criticalZ:ℂ) θ hθ
  simp_rw [markedEntire_critical,criticalF_eq_native,actual_H_trace,←Complex.ofReal_mul] at hm
  rw [intervalIntegral.integral_ofReal] at hm
  exact_mod_cast hm

end WP.V5.Brownian.StationaryAnalytic
