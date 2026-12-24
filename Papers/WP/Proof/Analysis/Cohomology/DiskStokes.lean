import Papers.WP.Proof.Analysis.Cohomology.DiskPolarForms
import Papers.WP.Proof.Analysis.Cohomology.DiskAlternatingArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace WP.Geometry.DiskStokes
open SmoothForms MeasureTheory
open scoped ContDiff

theorem polarPullback_area (a : smoothForms ℂ ℂ 1) (p : Plane) :
    extDeriv (polarPullback a) p ![(1,0),(0,1)] = p.1 • areaCoefficient a (polarMap p) := by
  rw [polarPullback_extDeriv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hv : (polarDifferential p ∘ ![(1,0),(0,1)]) =
      ![(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I,
        (-(p.1 * Real.sin p.2) : ℝ) + (p.1 * Real.cos p.2 : ℝ) * Complex.I] := by
    funext k
    fin_cases k <;> simp
  rw [hv]
  exact DiskAlternatingArea.twoForm_polar_tangents _ _ _

theorem polarPullback_area_continuous (a : smoothForms ℂ ℂ 1) :
    Continuous (fun p => extDeriv (polarPullback a) p ![(1,0),(0,1)]) := by
  simp_rw [polarPullback_area]
  exact continuous_fst.smul ((areaCoefficient_continuous a).comp polarMap_smooth.continuous)

theorem polarRectangle_stokes (a : smoothForms ℂ ℂ 1) (R : ℝ) :
    (∫ r in 0..R, ∫ t in (-Real.pi)..Real.pi,
      r • areaCoefficient a (polarMap (r,t))) =
      ∫ t in (-Real.pi)..Real.pi, circleComponent a R t := by
  have h := rectangle_stokes (polarPullback_differentiable a)
    (polarPullback_area_continuous a) 0 R (-Real.pi) Real.pi
  simp_rw [polarPullback_area, polarPullback_radial_endpoints,
    polarPullback_angular_zero, polarPullback_angular] at h
  simpa only [sub_self, zero_add, intervalIntegral.integral_zero, sub_zero] using h

theorem circleComponent_integral_period (a : smoothForms ℂ ℂ 1) (R : ℝ) :
    (∫ t in (-Real.pi)..Real.pi, circleComponent a R t) =
      ∫ t in 0..(2 * Real.pi), circleComponent a R t := by
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
    (circleComponent_periodic a R).intervalIntegral_add_eq (-Real.pi) 0

/-- Actual disk Stokes, with the positively oriented basis `(1,I)` and counterclockwise
circle tangent. The form is the original globally smooth alternating one-form. -/
theorem integral_closedDisk_extDeriv (a : smoothForms ℂ ℂ 1) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.closedBall (0 : ℂ) R, extDeriv a.val z ![1,Complex.I]) =
      ∫ t in 0..(2 * Real.pi), a.val (circleMap 0 R t) ![deriv (circleMap 0 R) t] := by
  change (∫ z in Metric.closedBall (0 : ℂ) R, areaCoefficient a z) =
    ∫ t in 0..(2 * Real.pi), circleComponent a R t
  rw [DiskPolarIntegral.integral_closedBall_zero_eq_polar (areaCoefficient_continuous a) hR]
  exact (polarRectangle_stokes a R).trans (circleComponent_integral_period a R)

/-- The explicit tangent normalization in disk Stokes. -/
theorem integral_closedDisk_extDeriv_exp (a : smoothForms ℂ ℂ 1) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.closedBall (0 : ℂ) R, extDeriv a.val z ![1,Complex.I]) =
      ∫ t in 0..(2 * Real.pi), a.val (circleMap 0 R t)
        ![((R : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)] := by
  rw [integral_closedDisk_extDeriv a hR]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  congr 2
  rw [deriv_circleMap, circleMap_zero]
  ring

theorem circleComponent_continuous (a : smoothForms ℂ ℂ 1) (R : ℝ) :
    Continuous (circleComponent a R) := by
  have h := (component_differentiable (polarPullback_differentiable a) (0,1)).continuous.comp
    (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (R,t)))
  simpa only [Function.comp_def, polarPullback_angular] using h

theorem circleComponent_intervalIntegrable (a : smoothForms ℂ ℂ 1) (R s t : ℝ) :
    IntervalIntegrable (circleComponent a R) volume s t :=
  (circleComponent_continuous a R).intervalIntegrable s t

end WP.Geometry.DiskStokes
