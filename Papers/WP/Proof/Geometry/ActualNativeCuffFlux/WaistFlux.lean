import Papers.WP.Proof.Geometry.ActualNativeCuffFlux.AxisWaist
import Papers.WP.Proof.Geometry.JointCarrierFlux.CyclicFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CuffFlux
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The literal divergence-one cyclic calibration, evaluated on the actual
coordinate curve derivative of a true axis, is exactly zero. The actual
coordinate derivative is proved to exist by actual_axis_coordinate_curve;
no arbitrary trace or line-integral value is used. -/
theorem actual_axis_calibrated_integrand_zero
    (g : SL(2,ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (ht : ∀ t, g • a t = a (t+P)) (t : ℝ) :
    let c := fun r : ℝ => coordinates g hg (a r)
    (c t).1^2/(1+(c t).1^2)*(deriv c t).1 + (c t).1*(deriv c t).2 = 0 := by
  obtain ⟨s,he,_hd⟩ := actual_axis_coordinate_curve g hg a ha P hP ht
  change (coordinates g hg (a t)).1^2/(1+(coordinates g hg (a t)).1^2)*_ +
    (coordinates g hg (a t)).1*_ = 0
  rw [he t]
  exact JointCarrierFlux.cyclic_covector_zero_waist _ _

/-- No physical cuff term survives in the actual cyclic calibration on
ANY parameter interval, in either orientation. This only evaluates the
cuff flux; applying Green to a face with this cuff is a separate OWN step. -/
theorem actual_axis_calibrated_interval_flux_zero
    (g : SL(2,ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (ht : ∀ t, g • a t = a (t+P)) (a0 b0 : ℝ) :
    let c := fun r : ℝ => coordinates g hg (a r)
    (∫ t in a0..b0, (c t).1^2/(1+(c t).1^2)*(deriv c t).1 + (c t).1*(deriv c t).2) = 0 := by
  have hzero : (fun t : ℝ =>
      (coordinates g hg (a t)).1^2/(1+(coordinates g hg (a t)).1^2)*
        (deriv (fun r : ℝ => coordinates g hg (a r)) t).1 +
      (coordinates g hg (a t)).1*(deriv (fun r : ℝ => coordinates g hg (a r)) t).2) = 0 := by
    funext t
    exact actual_axis_calibrated_integrand_zero g hg a ha P hP ht t
  change (∫ t in a0..b0, _) = 0
  rw [hzero]
  exact intervalIntegral.integral_zero

end WP.V5.Stage1.CuffFlux
