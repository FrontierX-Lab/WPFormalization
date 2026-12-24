import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.CompactParameterDerivative
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualVolterra

/-! Differentiate the ALREADY PROVED entire parameter convolution. The actual
mixed F/H convolution follows without a probability or eigenfunction premise. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set Filter MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma mixed_parameter_convolution (y:ℂ) (θ:ℝ) (hθ:0≤θ) :
    (∫ t:ℝ in 0..θ,
      deriv X ((t:ℂ)^2*y)*markedEntire (θ-t) y+
      markedEntire t y*deriv X (((θ-t:ℝ):ℂ)^2*y))=
      2*(θ:ℂ)*markedEntire θ y := by
  let F:ℂ→ℝ→ℂ:=fun w t=>markedEntire t w*markedEntire (θ-t) w
  let G:ℂ→ℝ→ℂ:=fun w t=>deriv X ((t:ℂ)^2*w)*markedEntire (θ-t) w+
    markedEntire t w*deriv X (((θ-t:ℝ):ℂ)^2*w)
  have hX1:Continuous (deriv X):=by simpa only [iteratedDeriv_one] using (iteratedDeriv_X_differentiable 1).continuous
  have hX2:Continuous (iteratedDeriv 2 X):=(iteratedDeriv_X_differentiable 2).continuous
  have hF:Continuous (fun p:ℂ×ℝ=>F p.1 p.2):=by
    dsimp [F,markedEntire]
    fun_prop
  have hG:Continuous (fun p:ℂ×ℝ=>G p.1 p.2):=by
    dsimp [G,markedEntire]
    fun_prop
  have hd:∀ w:ℂ,∀ t:ℝ,HasDerivAt (fun v:ℂ=>F v t) (G w t) w := by
    intro w t
    exact (markedEntire_hasDerivAt t w).mul (markedEntire_hasDerivAt (θ-t) w)
  have hi:=complex_compact_parameter_integral F G hF hG hd 0 θ y
  have he:(fun w:ℂ=>∫ t:ℝ in 0..θ,F w t)=
      (fun w:ℂ=>2*(θ:ℂ)*w^2*iteratedDeriv 3 X ((θ:ℂ)^2*w)):=
    funext (fun w=>actual_marked_volterra_convolution w θ hθ)
  rw [he] at hi
  have h3:HasDerivAt (iteratedDeriv 3 X) (iteratedDeriv 4 X ((θ:ℂ)^2*y)) ((θ:ℂ)^2*y) := by
    simpa only [←iteratedDeriv_succ] using (iteratedDeriv_X_differentiable 3 _).hasDerivAt
  have hcomp:=h3.comp y ((hasDerivAt_id y).const_mul ((θ:ℂ)^2))
  have hp:=((hasDerivAt_pow 2 y).const_mul (2*(θ:ℂ))).mul hcomp
  have hr:HasDerivAt (fun w:ℂ=>2*(θ:ℂ)*w^2*iteratedDeriv 3 X ((θ:ℂ)^2*w))
      (2*(θ:ℂ)*markedEntire θ y) y := by
    convert hp using 1
    · rfl
    · have hode:=X_complex_ode_iterated 2 ((θ:ℂ)^2*y)
      norm_num at hode
      dsimp only [markedEntire]
      simp only [Function.comp_apply,mul_one]
      linear_combination (-2*(θ:ℂ)*y)*hode
  exact hi.unique hr

end WP.V5.Brownian.StationaryAnalytic
