import Papers.WP.Proof.RandomGeometry.V5BCNative.Doeblin.Measure
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselBounds

/-! Complete original Doeblin head from the same actual scalar functions.
Every analytic bound is obtained from a proved actual producer internally. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.Doeblin
open Set MeasureTheory
open WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.BC.CoefficientRoot
open scoped ENNReal

theorem spine_doeblin_proved : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ θ : SpineType,
      ENNReal.ofReal ε • stationaryTypeMeasure ≤ spineTransitionMeasure θ := by
  obtain ⟨cF, CF, hcF, hCF, hF⟩ := actual_critical_function_bounds_closed
  obtain ⟨cH, CH, hcH, hCH, hH⟩ := actual_H_linear_boundary_bounds_closed
  obtain ⟨cD, CD, hcD, hCD, hD⟩ := actual_reflected_H_deriv_bounds_closed
  obtain ⟨ε, he, he1, hminor⟩ := measure_minorization Fcrit H Real.pi
    (Real.cos WP.firstJ₀Zero) cF CH CD Real.pi_pos hcF hCH hCD
    actual_Fcrit_continuous.continuousOn
    (fun a ha => (hF a ha).1) criticalH_native_pos
    (fun θ hθ => (hH θ ⟨hθ.1, hθ.2.le⟩).2)
    (fun b hb => (hD b ⟨hb.1, hb.2.le⟩).2)
  refine ⟨ε, he, he1, ?_⟩
  intro θ
  simpa only [spineTransitionMeasure, stationaryTypeMeasure,
    spineTransitionDensity, stationaryTypeDensity] using hminor θ θ.property

end WP.V5.Brownian.Doeblin
