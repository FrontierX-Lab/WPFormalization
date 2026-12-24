import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualStationaryMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualTransitionMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.IntervalDensityProbability

/-! The complete original two-part probability head for the literal stationary
and transition measures, discharged with the actual analytic identities. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open Set MeasureTheory

theorem spine_density_probabilities_proved :
    IsProbabilityMeasure stationaryTypeMeasure ∧
      ∀ θ:SpineType,IsProbabilityMeasure (spineTransitionMeasure θ) := by
  constructor
  · unfold stationaryTypeMeasure
    exact interval_density_probability stationaryTypeDensity Real.pi Real.pi_pos.le
      actual_stationary_density_continuous.continuousOn actual_stationary_density_nonneg
      actual_stationary_density_integral
  · intro θ
    unfold spineTransitionMeasure
    exact interval_density_probability (spineTransitionDensity θ.val) Real.pi Real.pi_pos.le
      (actual_transition_density_continuousOn θ.val ⟨θ.property.1,θ.property.2.le⟩)
      (fun b hb=>actual_transition_density_nonneg θ.val b θ.property hb)
      (actual_transition_density_integral θ.val θ.property)

end WP.V5.Brownian.StationaryAnalytic
