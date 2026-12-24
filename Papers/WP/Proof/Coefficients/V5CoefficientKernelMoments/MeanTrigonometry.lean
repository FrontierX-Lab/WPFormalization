import Papers.WP.Proof.Coefficients.AdjacentSaddleCalibration

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.KernelMoments
open Set Filter WP.Coefficients
open scoped Topology

lemma actual_unscaled_mean_trig (z : ℝ) (hz : z∈Ioc (0:ℝ) (r 0)) :
    unscaledMean z=(3-trigDensity (Real.sqrt (2*z)))/2 := by
  by_cases he : z=r 0
  · subst z
    rw [unscaledMean_at_r]
    have ht : 2*r 0=Real.pi^2 := by rw [r_zero_value];ring
    rw [ht,Real.sqrt_sq_eq_abs,abs_of_pos Real.pi_pos]
    simp only [trigDensity,Real.sin_pi,mul_zero,zero_div,sub_zero]
  · have hzp : 0<2*z := by linarith [hz.1]
    have ht : (Real.sqrt (2*z))^2=2*z := Real.sq_sqrt hzp.le
    have htp : 0<Real.sqrt (2*z) := Real.sqrt_pos.mpr hzp
    have hzlt : z<r 0 := lt_of_le_of_ne hz.2 he
    have htz : Real.sqrt (2*z)<Real.pi := by
      rw [r_zero_value] at hzlt
      nlinarith [Real.pi_pos]
    have hh := unscaledMean_trig (Real.sqrt (2*z)) ⟨htp,htz⟩
    have hez : (Real.sqrt (2*z))^2/2=z := by rw [ht];ring
    rw [hez] at hh
    linarith

end WP.V5.CoefficientsVolume.KernelMoments
