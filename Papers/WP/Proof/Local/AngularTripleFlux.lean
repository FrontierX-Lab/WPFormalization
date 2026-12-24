import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualHHConvolution
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselBounds
import Papers.WP.Proof.Analysis.BesselODE
import Papers.WP.Proof.Analysis.BesselBranches

/-! A primitive for the third convolution of the harmonic Bessel trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

def angularFrequency : ℝ := firstJ₀Zero / Real.pi

theorem angularFrequency_pos : 0 < angularFrequency := div_pos firstJ0Zero_pos Real.pi_pos

theorem angularFrequency_sq : angularFrequency ^ 2 = 4 * WP.V5.BC.criticalZ := by
  rw [angularFrequency,WP.V5.BC.criticalZ_eq_firstJ0]
  ring

theorem angular_XR (t : ℝ) : XR (t^2 * WP.V5.BC.criticalZ) = t^2 * Fcrit t := by
  let z := t^2 * WP.V5.BC.criticalZ
  have h := congrArg Complex.re (X_complex_ode (z : ℂ))
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.zero_re] at h
  rw [← criticalF_eq_native,WP.V5.BC.criticalF]
  change (WP.X (z : ℂ)).re = t^2 * (-WP.V5.BC.criticalZ * (iteratedDeriv 2 WP.X z).re)
  linear_combination h

def besselFlux (t : ℝ) := 2 * XR (t^2 * WP.V5.BC.criticalZ) / angularFrequency^2

theorem besselFlux_deriv (t : ℝ) : HasDerivAt besselFlux (t * H t) t := by
  have hd : HasDerivAt (fun x : ℝ => x^2 * WP.V5.BC.criticalZ)
      (2*t*WP.V5.BC.criticalZ) t := by
    convert ((hasDerivAt_id t).pow 2).mul_const WP.V5.BC.criticalZ using 1
    · rfl
    · simp
  have h := (((XR_hasDerivAt _).comp t hd).const_mul 2).div_const (angularFrequency^2)
  convert h using 1
  · rfl
  rw [angularFrequency_sq,← criticalH_eq_native,WP.V5.BC.criticalH]
  field_simp [WP.V5.BC.criticalZ_pos.ne']
  ring

theorem besselFlux_balance (t : ℝ) :
    t * (-2*t*Fcrit t) + angularFrequency^2 * besselFlux t = 0 := by
  rw [besselFlux,angular_XR,mul_div_cancel₀ _ (pow_ne_zero 2 angularFrequency_pos.ne')]
  ring

end WP.V5.Brownian.StationaryAnalytic
