import Papers.WP.Proof.Analysis.Cohomology.DiskStokes
import Papers.WP.Proof.Analysis.Cohomology.DiskTranslationIntegral

noncomputable section
namespace WP.Geometry.DiskStokes
open SmoothForms MeasureTheory
open scoped ContDiff

/-- Translation of the actual smooth one-form, with the derivative of translation equal to `id`. -/
def translatedForm (a : smoothForms ℂ ℂ 1) (c : ℂ) : smoothForms ℂ ℂ 1 :=
  ⟨fun z => a.val (c+z), (smooth ℂ ℂ a).comp (contDiff_const.add contDiff_id)⟩

theorem translatedForm_extDeriv (a : smoothForms ℂ ℂ 1) (c z : ℂ) :
    extDeriv (translatedForm a c).val z = extDeriv a.val (c+z) := by
  have hf : ContDiff ℝ ∞ (fun z : ℂ => c+z) := contDiff_const.add contDiff_id
  have h := extDeriv_pullback (((smooth ℂ ℂ a).differentiable (by simp)) (c+z))
    hf.contDiffAt (by simp)
  have hd : ∀ x : ℂ, fderiv ℝ (fun y : ℂ => c+y) x = ContinuousLinearMap.id ℝ ℂ :=
    fun x => ((hasFDerivAt_id x).const_add c).fderiv
  simp only [hd] at h
  convert h using 1 <;> rfl

/-- Stokes for every actual closed complex disk, with its standard real area orientation. -/
theorem integral_closedBall_extDeriv (a : smoothForms ℂ ℂ 1) (c : ℂ)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.closedBall c R, extDeriv a.val z ![1,Complex.I]) =
      ∫ t in 0..(2 * Real.pi), a.val (circleMap c R t) ![deriv (circleMap c R) t] := by
  rw [DiskTranslationIntegral.integral_closedBall_eq_translate]
  have h := integral_closedDisk_extDeriv (translatedForm a c) hR
  simp_rw [translatedForm_extDeriv] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t _
  simp [translatedForm, circleMap, deriv_circleMap]

/-- Explicit angular tangent for a circle with arbitrary center and nonnegative radius. -/
theorem integral_closedBall_extDeriv_exp (a : smoothForms ℂ ℂ 1) (c : ℂ)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.closedBall c R, extDeriv a.val z ![1,Complex.I]) =
      ∫ t in 0..(2 * Real.pi), a.val (circleMap c R t)
        ![((R : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)] := by
  rw [integral_closedBall_extDeriv a c hR]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  congr 2
  rw [deriv_circleMap, circleMap_zero]
  ring

theorem extDeriv_integrableOn_closedBall (a : smoothForms ℂ ℂ 1) (c : ℂ) (R : ℝ) :
    IntegrableOn (fun z => extDeriv a.val z ![1,Complex.I]) (Metric.closedBall c R) :=
  (areaCoefficient_continuous a).continuousOn.integrableOn_compact (isCompact_closedBall c R)

theorem circle_integrand_intervalIntegrable (a : smoothForms ℂ ℂ 1) (c : ℂ) (R s t : ℝ) :
    IntervalIntegrable (fun θ => a.val (circleMap c R θ) ![deriv (circleMap c R) θ]) volume s t := by
  have h := circleComponent_intervalIntegrable (translatedForm a c) R s t
  change IntervalIntegrable (fun θ => (translatedForm a c).val (circleMap 0 R θ)
    ![deriv (circleMap 0 R) θ]) volume s t at h
  simpa [translatedForm, circleMap, deriv_circleMap] using h

end WP.Geometry.DiskStokes
