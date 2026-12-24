import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualHHConvolution

/-! Sign and exact mass of the literal stationary density. Both follow from
the actual Bessel convolution, including its printed cosine normalization. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

lemma actual_H_deriv_continuous : Continuous (deriv H) := by
  have he:deriv H=(fun t:ℝ=>-2*t*Fcrit t):=funext (fun t=>(actual_H_hasDerivAt t).deriv)
  rw [he]
  exact (continuous_const.mul continuous_id).mul actual_Fcrit_continuous

lemma actual_stationary_numerator_integral :
    (∫t:ℝ in 0..Real.pi,H t*deriv H (Real.pi-t))=Real.cos WP.firstJ₀Zero := by
  have hh:=actual_HH_derivative_cosine Real.pi
  rw [actual_H_pi_zero,zero_add,div_mul_cancel₀ _ Real.pi_ne_zero] at hh
  have he:=intervalIntegral.integral_comp_sub_left
    (fun t:ℝ=>deriv H t*H (Real.pi-t)) Real.pi (a:=0) (b:=Real.pi)
  simp only [sub_self,sub_zero] at he
  rw [←hh,←he]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show Real.pi-(Real.pi-t)=t by ring]
  exact mul_comm _ _

lemma actual_cos_first_zero_neg : Real.cos WP.firstJ₀Zero<0 := by
  have hc:Continuous (fun t:ℝ=>-(H t*deriv H (Real.pi-t))):=
    (actual_H_continuous.mul (actual_H_deriv_continuous.comp (continuous_const.sub continuous_id))).neg
  have hp:0<(∫t:ℝ in 0..Real.pi,-(H t*deriv H (Real.pi-t))) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) ?_ Real.pi_pos
    intro t ht
    have hh:=criticalH_native_pos t ⟨ht.1.le,ht.2⟩
    have harg:Real.pi-t∈Icc (0:ℝ) Real.pi:=⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hF:=criticalF_native_pos (Real.pi-t) harg
    rw [(actual_H_hasDerivAt (Real.pi-t)).deriv]
    have hd:-2*(Real.pi-t)*Fcrit (Real.pi-t)<0:=by
      have hp:0<Real.pi-t:=by linarith [ht.2]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) hF
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hh hd)
  rw [intervalIntegral.integral_neg,actual_stationary_numerator_integral] at hp
  linarith

lemma actual_H_nonneg_closed (t:ℝ) (ht:t∈Icc 0 Real.pi) : 0≤H t := by
  rcases lt_or_eq_of_le ht.2 with hlt|heq
  · exact (criticalH_native_pos t ⟨ht.1,hlt⟩).le
  · rw [heq,actual_H_pi_zero]

lemma actual_stationary_density_nonneg (t:ℝ) (ht:t∈Icc 0 Real.pi) :
    0 ≤ stationaryTypeDensity t := by
  unfold stationaryTypeDensity
  have hH:=actual_H_nonneg_closed t ht
  have hF:=criticalF_native_pos (Real.pi-t) (show Real.pi-t∈Icc (0:ℝ) Real.pi from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  rw [(actual_H_hasDerivAt (Real.pi-t)).deriv]
  apply div_nonneg_of_nonpos
  · exact mul_nonpos_of_nonneg_of_nonpos hH
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [ht.2])) hF.le)
  · exact actual_cos_first_zero_neg.le

lemma actual_stationary_density_continuous : Continuous stationaryTypeDensity := by
  unfold stationaryTypeDensity
  exact (actual_H_continuous.mul
    (actual_H_deriv_continuous.comp (continuous_const.sub continuous_id))).div_const _

lemma actual_stationary_density_integral :
    (∫t:ℝ in 0..Real.pi,stationaryTypeDensity t)=1 := by
  unfold stationaryTypeDensity
  rw [intervalIntegral.integral_div,actual_stationary_numerator_integral]
  exact div_self (ne_of_lt actual_cos_first_zero_neg)

end WP.V5.Brownian.StationaryAnalytic
