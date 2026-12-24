import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualConvolutionPrimitive

/-! Exact mass of each actual transition density, including initial angle zero.
The varying lower endpoint is retained literally as max(0,theta-b). -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

lemma actual_transition_inner_primitive (θ b:ℝ) (hθ:θ∈Icc 0 Real.pi)
    (hb:b∈Icc 0 Real.pi) :
    (∫a in Icc (max 0 (θ-b)) (Real.pi-b),Fcrit a)=
      actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ-b)) := by
  have hle:max 0 (θ-b)≤Real.pi-b:=max_le (by linarith [hb.2]) (by linarith [hθ.2])
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hle,actual_F_integral_sub]

lemma actual_primitive_cutoff_convolution (θ:ℝ) (hθ:θ∈Icc 0 Real.pi) :
    (∫b:ℝ in 0..Real.pi,H b*actualFPrimitive (max 0 (θ-b)))=
      (∫b:ℝ in 0..θ,H b*actualFPrimitive (θ-b)) := by
  have hc:Continuous (fun b:ℝ=>H b*actualFPrimitive (max 0 (θ-b))) := by
    exact actual_H_continuous.mul (actualFPrimitive_continuous.comp
      (continuous_const.max (continuous_const.sub continuous_id)))
  have hs:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 θ) (hc.intervalIntegrable θ Real.pi)
  have hz:(∫b:ℝ in θ..Real.pi,H b*actualFPrimitive (max 0 (θ-b)))=0 := by
    have he:(∫b:ℝ in θ..Real.pi,H b*actualFPrimitive (max 0 (θ-b)))=(∫_:ℝ in θ..Real.pi,(0:ℝ)):=by
      apply intervalIntegral.integral_congr
      intro b hb
      dsimp only
      rw [uIcc_of_le hθ.2] at hb
      rw [max_eq_left (by linarith [hb.1]),actualFPrimitive_zero,mul_zero]
    simpa using he
  rw [hz,add_zero] at hs
  rw [←hs]
  apply intervalIntegral.integral_congr
  intro b hb
  dsimp only
  rw [uIcc_of_le hθ.1] at hb
  rw [max_eq_right (by linarith [hb.2])]

lemma actual_transition_density_formula (θ b:ℝ) (hθ:θ∈Icc 0 Real.pi)
    (hb:b∈Icc 0 Real.pi) :
    spineTransitionDensity θ b=(2/H θ)*(H b*
      (actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ-b)))) := by
  unfold spineTransitionDensity
  rw [actual_transition_inner_primitive θ b hθ hb]
  ring

lemma actual_transition_density_continuousOn (θ:ℝ) (hθ:θ∈Icc 0 Real.pi) :
    ContinuousOn (spineTransitionDensity θ) (Icc 0 Real.pi) := by
  have hc:Continuous (fun b:ℝ=>(2/H θ)*(H b*
      (actualFPrimitive (Real.pi-b)-actualFPrimitive (max 0 (θ-b))))) := by
    exact continuous_const.mul (actual_H_continuous.mul
      ((actualFPrimitive_continuous.comp (continuous_const.sub continuous_id)).sub
        (actualFPrimitive_continuous.comp
          (continuous_const.max (continuous_const.sub continuous_id)))))
  exact hc.continuousOn.congr (fun b hb=>actual_transition_density_formula θ b hθ hb)

lemma actual_transition_density_nonneg (θ b:ℝ) (hθ:θ∈Ico 0 Real.pi)
    (hb:b∈Icc 0 Real.pi) : 0 ≤ spineTransitionDensity θ b := by
  unfold spineTransitionDensity
  have hH:=criticalH_native_pos θ hθ
  have hbH:0≤H b:=by
    rcases lt_or_eq_of_le hb.2 with hlt|heq
    · exact (criticalH_native_pos b ⟨hb.1,hlt⟩).le
    · rw [heq,actual_H_pi_zero]
  apply mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hbH) hH.le)
  apply setIntegral_nonneg measurableSet_Icc
  intro a ha
  apply (criticalF_native_pos a _).le
  exact ⟨(le_max_left _ _).trans ha.1,by linarith [ha.2,hb.1]⟩

lemma actual_transition_density_integral (θ:ℝ) (hθ:θ∈Ico 0 Real.pi) :
    (∫b:ℝ in 0..Real.pi,spineTransitionDensity θ b)=1 := by
  have hθc:θ∈Icc (0:ℝ) Real.pi:=⟨hθ.1,hθ.2.le⟩
  have hc1:Continuous (fun b:ℝ=>H b*actualFPrimitive (Real.pi-b)):=
    actual_H_continuous.mul (actualFPrimitive_continuous.comp (continuous_const.sub continuous_id))
  have hc2:Continuous (fun b:ℝ=>H b*actualFPrimitive (max 0 (θ-b))):=
    actual_H_continuous.mul (actualFPrimitive_continuous.comp
      (continuous_const.max (continuous_const.sub continuous_id)))
  have he:(∫b:ℝ in 0..Real.pi,spineTransitionDensity θ b)=
      (2/H θ)*((∫b:ℝ in 0..Real.pi,H b*actualFPrimitive (Real.pi-b))-
        (∫b:ℝ in 0..Real.pi,H b*actualFPrimitive (max 0 (θ-b)))) := by
    rw [←intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le Real.pi_pos.le] at hb
    rw [actual_transition_density_formula θ b hθc hb]
    ring
  rw [he,actual_primitive_cutoff_convolution θ hθc,
    actual_H_primitive_convolution Real.pi Real.pi_pos.le,
    actual_H_primitive_convolution θ hθ.1,actual_H_pi_zero]
  field_simp [ne_of_gt (criticalH_native_pos θ hθ)]
  ring

end WP.V5.Brownian.StationaryAnalytic
