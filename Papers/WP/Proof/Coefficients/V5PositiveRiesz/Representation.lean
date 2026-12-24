import Mathlib

set_option autoImplicit false
noncomputable section
universe u
namespace WP.V5.Stage1.PositiveRiesz
open MeasureTheory CompactlySupportedContinuousMap

/-- Direct Mathlib realization of the original positive RMK statement. -/
theorem positive_riesz_representation_proved {X : Type u}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ) :
    ∃! μ : Measure X, μ.Regular ∧ IsLocallyFiniteMeasure μ ∧
      ∀ f : CompactlySupportedContinuousMap X ℝ, (∫ x, f x ∂μ) = Λ f := by
  refine ⟨RealRMK.rieszMeasure Λ, ⟨inferInstance,inferInstance,RealRMK.integral_rieszMeasure Λ⟩, ?_⟩
  intro μ hμ
  let _ : μ.Regular := hμ.1
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    (hμ.2.2 f).trans (RealRMK.integral_rieszMeasure Λ f).symm

end WP.V5.Stage1.PositiveRiesz
