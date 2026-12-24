import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualStationaryMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualTransitionMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact stationary marginal identity before the Borel-set Tonelli step.
The reflected derivative and literal moving cutoff are both retained. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

lemma actual_primitive_cutoff_right (w:ℝ→ℝ) (hw:Continuous w)
    (b:ℝ) (hb:b∈Icc 0 Real.pi) :
    (∫θ:ℝ in 0..Real.pi,w θ*actualFPrimitive (max 0 (θ-b)))=
      (∫θ:ℝ in b..Real.pi,w θ*actualFPrimitive (θ-b)) := by
  have hc:Continuous (fun θ:ℝ=>w θ*actualFPrimitive (max 0 (θ-b))):=
    hw.mul (actualFPrimitive_continuous.comp
      (continuous_const.max (continuous_id.sub continuous_const)))
  have hs:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b Real.pi)
  have hz:(∫θ:ℝ in 0..b,w θ*actualFPrimitive (max 0 (θ-b)))=0 := by
    have he:(∫θ:ℝ in 0..b,w θ*actualFPrimitive (max 0 (θ-b)))=(∫_:ℝ in 0..b,(0:ℝ)):=by
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [uIcc_of_le hb.1] at hθ
      rw [max_eq_left (by linarith [hθ.2]),actualFPrimitive_zero,mul_zero]
    simpa using he
  rw [hz,zero_add] at hs
  rw [←hs]
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only
  rw [uIcc_of_le hb.2] at hθ
  rw [max_eq_right (by linarith [hθ.1])]

lemma actual_reflected_derivative_integral :
    (∫θ:ℝ in 0..Real.pi,deriv H (Real.pi-θ))=(-1:ℝ) := by
  have he:=intervalIntegral.integral_comp_sub_left (deriv H) Real.pi (a:=0) (b:=Real.pi)
  simp only [sub_self,sub_zero] at he
  rw [he]
  have hd:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=Real.pi) (fun t _=>(actual_H_hasDerivAt t).differentiableAt.hasDerivAt)
    (actual_H_deriv_continuous.intervalIntegrable _ _)
  rw [hd,actual_H_pi_zero,←criticalH_eq_native 0,WP.V5.BC.criticalH_zero]
  norm_num

lemma actual_reflected_primitive_integral (b:ℝ) (hb:b∈Icc 0 Real.pi) :
    (∫θ:ℝ in b..Real.pi,deriv H (Real.pi-θ)*actualFPrimitive (θ-b))=
      -actualFPrimitive (Real.pi-b)+(Real.pi-b)*Fcrit (Real.pi-b) := by
  have hw:Continuous (fun θ:ℝ=>deriv H (Real.pi-θ)*actualFPrimitive (θ-b)):=
    (actual_H_deriv_continuous.comp (continuous_const.sub continuous_id)).mul
      (actualFPrimitive_continuous.comp (continuous_id.sub continuous_const))
  have hv:Continuous (fun θ:ℝ=>H (Real.pi-θ)*Fcrit (θ-b)):=
    (actual_H_continuous.comp (continuous_const.sub continuous_id)).mul
      (actual_Fcrit_continuous.comp (continuous_id.sub continuous_const))
  have hd (θ:ℝ):HasDerivAt (fun t:ℝ=>H (Real.pi-t)*actualFPrimitive (t-b))
      (-(deriv H (Real.pi-θ)*actualFPrimitive (θ-b))+H (Real.pi-θ)*Fcrit (θ-b)) θ := by
    have hh:=((actual_H_hasDerivAt (Real.pi-θ)).differentiableAt.hasDerivAt).comp θ
      ((hasDerivAt_id θ).const_sub Real.pi)
    have ha:=(actualFPrimitive_hasDerivAt (θ-b)).comp θ ((hasDerivAt_id θ).sub_const b)
    convert hh.mul ha using 1
    · rfl
    · simp only [Function.comp_apply,id_eq,mul_one,mul_neg_one,neg_mul]
  have hf:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=b) (b:=Real.pi) (fun θ _=>hd θ) ((hw.neg.add hv).intervalIntegrable b Real.pi)
  rw [intervalIntegral.integral_add (f:=fun θ:ℝ=>-(deriv H (Real.pi-θ)*actualFPrimitive (θ-b)))
    (g:=fun θ:ℝ=>H (Real.pi-θ)*Fcrit (θ-b))
    (hw.neg.intervalIntegrable b Real.pi) (hv.intervalIntegrable b Real.pi),
    intervalIntegral.integral_neg] at hf
  have hreflect:(∫θ:ℝ in b..Real.pi,H (Real.pi-θ)*Fcrit (θ-b))=
      (Real.pi-b)*Fcrit (Real.pi-b) := by
    have he:=intervalIntegral.integral_comp_add_right
      (fun u:ℝ=>H (Real.pi-b-u)*Fcrit u) (-b) (a:=b) (b:=Real.pi)
    simp only [add_neg_cancel,←sub_eq_add_neg] at he
    have hsame:(∫θ:ℝ in b..Real.pi,H (Real.pi-θ)*Fcrit (θ-b))=
        (∫u:ℝ in 0..Real.pi-b,Fcrit u*H ((Real.pi-b)-u)):=by
      convert he using 1 <;> apply intervalIntegral.integral_congr <;> intro x _ <;> dsimp only <;> ring
    rw [hsame,actual_Fcrit_H_convolution (Real.pi-b) (by linarith [hb.2])]
  rw [hreflect,sub_self,sub_self,actualFPrimitive_zero,mul_zero,sub_zero,
    ←criticalH_eq_native 0,WP.V5.BC.criticalH_zero,one_mul] at hf
  linear_combination -hf

lemma actual_invariant_inner_integral (b:ℝ) (hb:b∈Icc 0 Real.pi) :
    (∫θ:ℝ in 0..Real.pi,deriv H (Real.pi-θ)*
      (actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ-b))))=
      -(Real.pi-b)*Fcrit (Real.pi-b) := by
  have hw:Continuous (fun θ:ℝ=>deriv H (Real.pi-θ)):=
    actual_H_deriv_continuous.comp (continuous_const.sub continuous_id)
  have hv:Continuous (fun θ:ℝ=>deriv H (Real.pi-θ)*actualFPrimitive (max 0 (θ-b))):=
    hw.mul (actualFPrimitive_continuous.comp
      (continuous_const.max (continuous_id.sub continuous_const)))
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (f:=fun θ:ℝ=>deriv H (Real.pi-θ)*actualFPrimitive (Real.pi-b))
      (g:=fun θ:ℝ=>deriv H (Real.pi-θ)*actualFPrimitive (max 0 (θ-b)))
      ((hw.mul continuous_const).intervalIntegrable _ _) (hv.intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    actual_reflected_derivative_integral,actual_primitive_cutoff_right _ hw b hb,
    actual_reflected_primitive_integral b hb]
  ring

end WP.V5.Brownian.StationaryAnalytic
