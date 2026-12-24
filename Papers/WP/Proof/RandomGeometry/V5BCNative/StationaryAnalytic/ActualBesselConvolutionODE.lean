import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.SegmentBesselConvolutionODE
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualMixedConvolution

/-! Actual critical order-zero Bessel function, its ODE, and the true
convolution Cauchy data. No spectral/Markov interface is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.Analysis.PainleveBorel Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot

noncomputable def entireCriticalH (z:ℂ):ℂ:=deriv X (z^2*(WP.V5.BC.criticalZ:ℂ))

lemma entireCriticalH_differentiable : Differentiable ℂ entireCriticalH := by
  have hd:Differentiable ℂ (deriv X):=by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  exact hd.comp ((differentiable_id.pow 2).mul_const _)

lemma entireCriticalH_hasDerivAt (z:ℂ) :
    HasDerivAt entireCriticalH
      (2*z*(WP.V5.BC.criticalZ:ℂ)*iteratedDeriv 2 X (z^2*(WP.V5.BC.criticalZ:ℂ))) z := by
  have hd:HasDerivAt (deriv X) (iteratedDeriv 2 X (z^2*(WP.V5.BC.criticalZ:ℂ)))
      (z^2*(WP.V5.BC.criticalZ:ℂ)):=by
    have hh:HasDerivAt (iteratedDeriv 1 X) (iteratedDeriv 2 X (z^2*(WP.V5.BC.criticalZ:ℂ)))
        (z^2*(WP.V5.BC.criticalZ:ℂ)):=by
      simpa only [←iteratedDeriv_succ] using
        (iteratedDeriv_X_differentiable 1 (z^2*(WP.V5.BC.criticalZ:ℂ))).hasDerivAt
    simpa only [iteratedDeriv_one] using hh
  convert hd.comp z ((hasDerivAt_pow 2 z).mul_const (WP.V5.BC.criticalZ:ℂ)) using 1
  · rfl
  · norm_num
    ring

lemma entireCriticalH_deriv (z:ℂ) :
    deriv entireCriticalH z=
      2*z*(WP.V5.BC.criticalZ:ℂ)*iteratedDeriv 2 X (z^2*(WP.V5.BC.criticalZ:ℂ)) :=
  (entireCriticalH_hasDerivAt z).deriv

lemma entireCriticalH_zero : entireCriticalH 0=1 := by
  simp only [entireCriticalH,zero_pow (by omega : (2:ℕ)≠0),zero_mul]
  simpa using iteratedDeriv_X_succ_zero 0

lemma entireCriticalH_deriv_zero : deriv entireCriticalH 0=0 := by
  simp only [entireCriticalH_deriv,mul_zero,zero_mul]

lemma entireCriticalH_ode (z:ℂ) :
    z*deriv (deriv entireCriticalH) z+deriv entireCriticalH z+
      (4*(WP.V5.BC.criticalZ:ℂ))*z*entireCriticalH z=0 := by
  have hd:HasDerivAt (iteratedDeriv 2 X) (iteratedDeriv 3 X (z^2*(WP.V5.BC.criticalZ:ℂ)))
      (z^2*(WP.V5.BC.criticalZ:ℂ)):=by
    simpa only [←iteratedDeriv_succ] using
      (iteratedDeriv_X_differentiable 2 (z^2*(WP.V5.BC.criticalZ:ℂ))).hasDerivAt
  have hc:=hd.comp z ((hasDerivAt_pow 2 z).mul_const (WP.V5.BC.criticalZ:ℂ))
  have hp:=(((hasDerivAt_id z).const_mul 2).mul_const (WP.V5.BC.criticalZ:ℂ)).mul hc
  have he:deriv entireCriticalH=(fun v:ℂ=>2*v*(WP.V5.BC.criticalZ:ℂ)*iteratedDeriv 2 X (v^2*(WP.V5.BC.criticalZ:ℂ))):=
    funext entireCriticalH_deriv
  have hv:=hp.deriv
  change deriv (fun v:ℂ=>2*v*(WP.V5.BC.criticalZ:ℂ)*iteratedDeriv 2 X (v^2*(WP.V5.BC.criticalZ:ℂ))) z=_ at hv
  rw [←he] at hv
  rw [hv,entireCriticalH_deriv]
  have ho:=X_complex_ode_iterated 1 (z^2*(WP.V5.BC.criticalZ:ℂ))
  simp only [Nat.cast_one,one_mul,iteratedDeriv_one] at ho
  dsimp only [entireCriticalH]
  norm_num only [pow_one,Function.comp_apply,mul_one,one_mul,id_eq]
  linear_combination (4*z*(WP.V5.BC.criticalZ:ℂ))*ho

lemma entireCriticalH_real (t:ℝ) : entireCriticalH (t:ℂ)=(H t:ℂ):=actual_H_trace t

lemma actual_HH_convolution_hasDerivAt (t:ℝ) :
    HasDerivAt (fun u:ℝ=>(segmentConvolution entireCriticalH entireCriticalH (u:ℂ)).re)
      ((entireCriticalH (t:ℂ)+segmentConvolution (deriv entireCriticalH) entireCriticalH (t:ℂ)).re) t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((segment_bessel_convolution_hasDerivAt entireCriticalH entireCriticalH_differentiable
      entireCriticalH_zero (t:ℂ)).comp_ofReal)

end WP.V5.Brownian.StationaryAnalytic
