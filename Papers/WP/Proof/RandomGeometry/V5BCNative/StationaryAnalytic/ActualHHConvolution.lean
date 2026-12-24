import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualBesselConvolutionODE
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.RealOscillatorUniqueness

/-! Actual H/H convolution and its derivative have the literal sine/cosine
normalization. The normalization is derived, not included in an interface. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.Analysis.PainleveBorel Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot

lemma actual_HH_sine_cosine (t:ℝ) :
    (segmentConvolution entireCriticalH entireCriticalH (t:ℂ)).re=
      Real.sin ((WP.firstJ₀Zero/Real.pi)*t)/(WP.firstJ₀Zero/Real.pi) ∧
    (entireCriticalH (t:ℂ)+segmentConvolution (deriv entireCriticalH) entireCriticalH (t:ℂ)).re=
      Real.cos ((WP.firstJ₀Zero/Real.pi)*t) := by
  let C:ℝ→ℝ:=fun u=>(segmentConvolution entireCriticalH entireCriticalH (u:ℂ)).re
  let D:ℝ→ℝ:=fun u=>(entireCriticalH (u:ℂ)+segmentConvolution (deriv entireCriticalH) entireCriticalH (u:ℂ)).re
  have hc:WP.firstJ₀Zero/Real.pi≠0:=div_ne_zero (ne_of_gt WP.firstJ0Zero_pos) Real.pi_ne_zero
  have hC:∀u:ℝ,HasDerivAt C (D u) u:=actual_HH_convolution_hasDerivAt
  have hk:4*WP.V5.BC.criticalZ=(WP.firstJ₀Zero/Real.pi)^2 := by
    rw [WP.V5.BC.criticalZ_eq_firstJ0]
    ring
  have hD (u:ℝ):HasDerivAt D (-(WP.firstJ₀Zero/Real.pi)^2*C u) u := by
    have hd:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((segment_bessel_convolution_first_hasDerivAt entireCriticalH
        (4*(WP.V5.BC.criticalZ:ℂ)) entireCriticalH_differentiable entireCriticalH_zero
        entireCriticalH_deriv_zero entireCriticalH_ode (u:ℂ)).comp_ofReal)
    convert hd using 1
    · rfl
    · dsimp only [C]
      change -(WP.firstJ₀Zero/Real.pi)^2 * (segmentConvolution entireCriticalH entireCriticalH (u:ℂ)).re =
        (-(4*(WP.V5.BC.criticalZ:ℂ))*segmentConvolution entireCriticalH entireCriticalH (u:ℂ)).re
      have hkc:-(4*(WP.V5.BC.criticalZ:ℂ))= ((-(WP.firstJ₀Zero/Real.pi)^2:ℝ):ℂ):=by
        rw [←hk]
        push_cast
        rfl
      rw [hkc]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hC0:C 0=0:=by simp [C,segmentConvolution]
  have hD0:D 0=1:=by simp [D,segmentConvolution,entireCriticalH_zero]
  exact real_oscillator_solution C D _ hc hC hD hC0 hD0 t

lemma entireCriticalH_deriv_real (t:ℝ) :
    deriv entireCriticalH (t:ℂ)=((deriv H t:ℝ):ℂ) := by
  have hd1:HasDerivAt (fun u:ℝ=>entireCriticalH (u:ℂ)) (deriv entireCriticalH (t:ℂ)) t:=
    ((entireCriticalH_differentiable (t:ℂ)).hasDerivAt).comp_ofReal
  have hd2:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((WP.V5.Brownian.AnalyticClosure.actual_H_hasDerivAt t))
  have he:(fun u:ℝ=>entireCriticalH (u:ℂ))=(fun u:ℝ=>(H u:ℂ)):=funext entireCriticalH_real
  rw [he] at hd1
  have hu:=hd1.unique hd2
  rwa [←(WP.V5.Brownian.AnalyticClosure.actual_H_hasDerivAt t).deriv] at hu

lemma segment_convolution_real_trace (f g:ℂ→ℂ) (fr gr:ℝ→ℝ)
    (hf:∀t:ℝ,f (t:ℂ)=(fr t:ℂ)) (hg:∀t:ℝ,g (t:ℂ)=(gr t:ℂ)) (u:ℝ) :
    segmentConvolution f g (u:ℂ)=(∫t:ℝ in 0..u,fr t*gr (u-t):ℝ) := by
  unfold segmentConvolution
  have he:(fun t:ℝ=>f ((t:ℂ)*(u:ℂ))*g ((1-(t:ℂ))*(u:ℂ)))=
      (fun t:ℝ=>Complex.ofReal (fr (u*t)*gr (u-u*t))):=by
    funext t
    have h1:(t:ℂ)*(u:ℂ)=((u*t:ℝ):ℂ):=by push_cast;ring
    have h2:(1-(t:ℂ))*(u:ℂ)=((u-u*t:ℝ):ℂ):=by push_cast;ring
    rw [h1,h2,hf,hg,←Complex.ofReal_mul]
  rw [he,intervalIntegral.integral_ofReal,←Complex.ofReal_mul]
  congr 1
  have hi:=intervalIntegral.smul_integral_comp_mul_left
    (fun t:ℝ=>fr t*gr (u-t)) u (a:=0) (b:=1)
  simpa only [smul_eq_mul,mul_zero,mul_one] using hi

lemma actual_HH_sine (t:ℝ) :
    (∫u:ℝ in 0..t,H u*H (t-u))=
      Real.sin ((WP.firstJ₀Zero/Real.pi)*t)/(WP.firstJ₀Zero/Real.pi) := by
  have h:=(actual_HH_sine_cosine t).1
  rw [segment_convolution_real_trace entireCriticalH entireCriticalH H H
    entireCriticalH_real entireCriticalH_real,Complex.ofReal_re] at h
  exact h

lemma actual_HH_derivative_cosine (t:ℝ) :
    H t+(∫u:ℝ in 0..t,deriv H u*H (t-u))=Real.cos ((WP.firstJ₀Zero/Real.pi)*t) := by
  have h:=(actual_HH_sine_cosine t).2
  rw [entireCriticalH_real,segment_convolution_real_trace (deriv entireCriticalH)
    entireCriticalH (deriv H) H entireCriticalH_deriv_real entireCriticalH_real,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at h
  exact h

end WP.V5.Brownian.StationaryAnalytic
