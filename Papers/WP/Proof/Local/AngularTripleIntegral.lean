import Papers.WP.Proof.Local.AngularTripleFlux

/-! Integration of the third convolution by the differentiated Bessel identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

def angularPrimitive (t x : ℝ) :=
  besselFlux x * Real.cos (angularFrequency * (t-x)) +
    (x * H x) * (Real.sin (angularFrequency * (t-x)) / angularFrequency)

theorem angularPrimitive_deriv (t x : ℝ) :
    HasDerivAt (angularPrimitive t)
      (H x * (Real.sin (angularFrequency * (t-x)) / angularFrequency)) x := by
  have ha : HasDerivAt (fun y => angularFrequency * (t-y)) (-angularFrequency) x := by
    simpa only [mul_neg_one] using ((hasDerivAt_id' x).const_sub t).const_mul angularFrequency
  have hc := (Real.hasDerivAt_cos _).comp x ha
  have hs := ((Real.hasDerivAt_sin _).comp x ha).div_const angularFrequency
  have hu := (hasDerivAt_id' x).mul (actual_H_hasDerivAt x)
  convert ((besselFlux_deriv x).mul hc).add (hu.mul hs) using 1
  · rfl
  dsimp only [Function.comp_apply,Pi.mul_apply]
  field_simp [angularFrequency_pos.ne']
  linear_combination -Real.sin (angularFrequency * (t-x)) * besselFlux_balance x

theorem angular_convolution_three (t : ℝ) :
    (∫ x in 0..t, H x * (∫ y in 0..t-x, H y * H (t-x-y))) = besselFlux t := by
  simp_rw [actual_HH_sine,show firstJ₀Zero / Real.pi = angularFrequency from rfl]
  have h : Continuous (fun x => H x * (Real.sin (angularFrequency * (t-x)) / angularFrequency)) :=
    actual_H_continuous.mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => angularPrimitive_deriv t x) (h.intervalIntegrable _ _)]
  have hz : besselFlux 0 = 0 := by simp [besselFlux,XR_zero]
  simp [angularPrimitive,hz]

theorem besselFlux_pi :
    besselFlux Real.pi = Real.pi ^ 2 * J1 firstJ₀Zero / firstJ₀Zero := by
  rw [besselFlux,angular_XR,angularFrequency,Fcrit,ite_eq_right Real.pi_ne_zero,
    mul_div_cancel_right₀ _ Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero,firstJ0Zero_pos.ne']

end WP.V5.Brownian.StationaryAnalytic
