import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualHHConvolution

/-! An actual primitive of F and its H convolution; these are literal integrals
of the original functions, not extra normalization data. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.Analysis.PainleveBorel Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

noncomputable def actualFPrimitive (t:ℝ):ℝ:=∫u:ℝ in 0..t,Fcrit u

lemma actualFPrimitive_hasDerivAt (t:ℝ):HasDerivAt actualFPrimitive (Fcrit t) t :=
  intervalIntegral.integral_hasDerivAt_right (actual_Fcrit_continuous.intervalIntegrable _ _)
    actual_Fcrit_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    actual_Fcrit_continuous.continuousAt

lemma actualFPrimitive_continuous : Continuous actualFPrimitive :=
  continuous_iff_continuousAt.mpr (fun t=>(actualFPrimitive_hasDerivAt t).continuousAt)

lemma actualFPrimitive_zero : actualFPrimitive 0=0:=by simp [actualFPrimitive]

lemma actual_F_integral_sub (a b:ℝ) :
    (∫t:ℝ in a..b,Fcrit t)=actualFPrimitive b-actualFPrimitive a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>actualFPrimitive_hasDerivAt t) (actual_Fcrit_continuous.intervalIntegrable a b)

noncomputable def entireCriticalF (z:ℂ):ℂ:=
  -(WP.V5.BC.criticalZ:ℂ)*iteratedDeriv 2 X (z^2*(WP.V5.BC.criticalZ:ℂ))

lemma entireCriticalF_differentiable : Differentiable ℂ entireCriticalF := by
  exact (((iteratedDeriv_X_differentiable 2).comp ((differentiable_id.pow 2).mul_const _)).const_mul _)

lemma entireCriticalF_real (t:ℝ) : entireCriticalF (t:ℂ)=(Fcrit t:ℂ) := by
  change markedEntire t (WP.V5.BC.criticalZ:ℂ)=(Fcrit t:ℂ)
  rw [markedEntire_critical,criticalF_eq_native]

noncomputable def entireFPrimitive : ℂ→ℂ:=segmentConvolution entireCriticalF (fun _=>1)

lemma entireFPrimitive_hasDerivAt (z:ℂ) : HasDerivAt entireFPrimitive (entireCriticalF z) z := by
  simpa only [entireFPrimitive,deriv_const,segmentConvolution,mul_zero,
    intervalIntegral.integral_zero,mul_one,add_zero] using
    entire_segment_convolution_hasDerivAt entireCriticalF (fun _=>1)
      entireCriticalF_differentiable (differentiable_const 1) z

lemma entireFPrimitive_differentiable : Differentiable ℂ entireFPrimitive :=
  fun z=>(entireFPrimitive_hasDerivAt z).differentiableAt

lemma entireFPrimitive_zero : entireFPrimitive 0=0:=by simp [entireFPrimitive,segmentConvolution]

lemma entireFPrimitive_real (t:ℝ) : entireFPrimitive (t:ℂ)=(actualFPrimitive t:ℂ) := by
  unfold entireFPrimitive actualFPrimitive
  rw [segment_convolution_real_trace entireCriticalF (fun _=>1) Fcrit (fun _=>1)
    entireCriticalF_real (fun _=>rfl)]
  simp only [mul_one]

lemma actual_HF_convolution (t:ℝ) (ht:0≤t) :
    (∫u:ℝ in 0..t,H u*Fcrit (t-u))=t*Fcrit t := by
  have he:=intervalIntegral.integral_comp_sub_left
    (fun u:ℝ=>Fcrit u*H (t-u)) t (a:=0) (b:=t)
  simp only [sub_self,sub_zero] at he
  rw [←actual_Fcrit_H_convolution t ht,←he]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show t-(t-u)=u by ring]
  exact mul_comm _ _

lemma actual_H_primitive_convolution_hasDerivAt (t:ℝ) (ht:0≤t) :
    HasDerivAt (fun s:ℝ=>∫u:ℝ in 0..s,H u*actualFPrimitive (s-u)) (t*Fcrit t) t := by
  have hd:=entire_segment_convolution_hasDerivAt entireCriticalH entireFPrimitive
    entireCriticalH_differentiable entireFPrimitive_differentiable (t:ℂ)
  rw [entireFPrimitive_zero,mul_zero,zero_add] at hd
  have he:deriv entireFPrimitive=entireCriticalF:=funext (fun z=>(entireFPrimitive_hasDerivAt z).deriv)
  rw [he,segment_convolution_real_trace entireCriticalH entireCriticalF H Fcrit
    entireCriticalH_real entireCriticalF_real,actual_HF_convolution t ht] at hd
  have hr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal
  have heq:(fun s:ℝ=>(segmentConvolution entireCriticalH entireFPrimitive (s:ℂ)).re)=
      (fun s:ℝ=>∫u:ℝ in 0..s,H u*actualFPrimitive (s-u)):=by
    funext s
    rw [segment_convolution_real_trace entireCriticalH entireFPrimitive H actualFPrimitive
      entireCriticalH_real entireFPrimitive_real,Complex.ofReal_re]
  change HasDerivAt (fun s:ℝ=>(segmentConvolution entireCriticalH entireFPrimitive (s:ℂ)).re) _ t at hr
  rw [heq] at hr
  exact hr

lemma actual_H_primitive_convolution (t:ℝ) (ht:0≤t) :
    (∫u:ℝ in 0..t,H u*actualFPrimitive (t-u))=(1-H t)/2 := by
  have hi:IntervalIntegrable (fun u:ℝ=>u*Fcrit u) volume 0 t :=
    (continuous_id.mul actual_Fcrit_continuous).intervalIntegrable _ _
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (fun u hu=>actual_H_primitive_convolution_hasDerivAt u
      (by rw [uIcc_of_le ht] at hu;exact hu.1)) hi
  have h2:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (fun u _=>actual_H_hasDerivAt u) (by simpa only [mul_assoc] using hi.const_mul (-2))
  have h0:H 0=1:=by rw [←criticalH_eq_native,WP.V5.BC.criticalH_zero]
  simp only [intervalIntegral.integral_same,sub_zero] at h1
  simp_rw [mul_assoc] at h2
  rw [intervalIntegral.integral_const_mul,h0] at h2
  linear_combination -h1-h2/2

end WP.V5.Brownian.StationaryAnalytic
