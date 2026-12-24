import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualInvariantJoint
import Mathlib.MeasureTheory.Measure.Prod

/-! The entire original invariant Borel-set identity for the actual two
printed densities. Tonelli is applied to a proved continuous product formula. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open Set MeasureTheory

theorem stationary_density_invariant_proved (B:Set ℝ) (hB:MeasurableSet B) :
    (∫⁻θ in Ico 0 Real.pi,ENNReal.ofReal (stationaryTypeDensity θ)*
      ∫⁻b in B∩Ico 0 Real.pi,ENNReal.ofReal (spineTransitionDensity θ b))=
      stationaryTypeMeasure B := by
  calc
    _=(∫⁻θ in Ico 0 Real.pi,∫⁻b in B∩Ico 0 Real.pi,
        ENNReal.ofReal (actualInvariantJoint θ b)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
      rw [←lintegral_const_mul' (ENNReal.ofReal (stationaryTypeDensity θ))
        (fun b:ℝ=>ENNReal.ofReal (spineTransitionDensity θ b)) ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ico)] with b hb
      rw [←ENNReal.ofReal_mul (actual_stationary_density_nonneg θ ⟨hθ.1,hθ.2.le⟩),
        actualInvariantJoint_eq_density θ b hθ ⟨hb.2.1,hb.2.2.le⟩]
    _=(∫⁻b in B∩Ico 0 Real.pi,∫⁻θ in Ico 0 Real.pi,
        ENNReal.ofReal (actualInvariantJoint θ b)) := by
      exact lintegral_lintegral_swap actualInvariantJoint_continuous.measurable.ennreal_ofReal.aemeasurable
    _=(∫⁻b in B∩Ico 0 Real.pi,ENNReal.ofReal (stationaryTypeDensity b)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ico)] with b hb
      exact actualInvariantJoint_lintegral b ⟨hb.2.1,hb.2.2.le⟩
    _=stationaryTypeMeasure B := by
      rw [stationaryTypeMeasure,withDensity_apply _ hB,Measure.restrict_restrict hB]

end WP.V5.Brownian.StationaryAnalytic
