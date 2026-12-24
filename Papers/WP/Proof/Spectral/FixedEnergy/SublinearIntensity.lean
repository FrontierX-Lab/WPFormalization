import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSpectralBottom
import Papers.WP.Proof.Critical.PantsEnergy.Intensity

/-! The fixed-energy limit intensity of Section 19 on the actual model. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Stage1.PantsEnergy
open scoped ENNReal

/-- The literal positive-waist measure μ* from (19.1). -/
def fixedEnergyWaistMeasure : Measure Waist := waistIntensity 1

theorem fixedEnergyWaistMeasure_eq_density :
    fixedEnergyWaistMeasure =
      ((volume : Measure ℝ).comap (fun s : Waist => s.val)).withDensity
        (fun s => ENNReal.ofReal (Real.sinh (s.val / 2) / (8 * Real.pi ^ 2))) := by
  have h (s : Waist) : (1 : ℝ) ^ 2 / (8 * Real.pi ^ 2) * Real.sinh (s.val / 2) =
      Real.sinh (s.val / 2) / (8 * Real.pi ^ 2) := by ring
  simp only [fixedEnergyWaistMeasure, waistIntensity, h]

/-- The actual bottom of the same two-cusp one-funnel Laplacian. -/
def fixedEnergyToSpectrum (F : ActualFunnelFamily) (s : Waist) : ActualOperator.LowEnergy :=
  ⟨actualFunnelEnergy F s, (actual_funnel_energy_bounds F s).1.le,
    (actual_funnel_energy_bounds F s).2⟩

theorem fixedEnergyToSpectrum_eq (F : ActualFunnelFamily) :
    fixedEnergyToSpectrum F = waistToEnergy actual_model_energy_range := by
  funext s
  apply Subtype.ext
  exact actual_funnel_spectral_bottom F s

/-- The actual pushforward ν* in (19.1), on the full half-open energy
interval that includes zero. -/
def fixedEnergyLimitMeasure (F : ActualFunnelFamily) : Measure ActualOperator.LowEnergy :=
  fixedEnergyWaistMeasure.map (fixedEnergyToSpectrum F)

theorem fixedEnergyLimitMeasure_eq_intensity (F : ActualFunnelFamily) :
    fixedEnergyLimitMeasure F = energyIntensity 1 actual_model_energy_range := by
  rw [fixedEnergyLimitMeasure, fixedEnergyToSpectrum_eq, fixedEnergyWaistMeasure, energyIntensity]

theorem fixedEnergyLimitMeasure_apply (F : ActualFunnelFamily)
    (B : Set ActualOperator.LowEnergy) (hB : MeasurableSet B) :
    fixedEnergyLimitMeasure F B =
      ∫⁻ s in (fixedEnergyToSpectrum F) ⁻¹' B,
        ENNReal.ofReal (Real.sinh (s.val / 2) / (8 * Real.pi ^ 2))
          ∂(volume : Measure ℝ).comap (fun s : Waist => s.val) := by
  have hm : Measurable (fixedEnergyToSpectrum F) := by
    rw [fixedEnergyToSpectrum_eq]
    exact (waistToEnergy_continuous actual_model_energy_range).measurable
  rw [fixedEnergyLimitMeasure, Measure.map_apply hm hB, fixedEnergyWaistMeasure_eq_density,
    withDensity_apply _ (hB.preimage hm)]

/-- The target is finite on compact energy windows up to but excluding the
continuous-spectrum endpoint, and every singleton, in particular zero,
has mass zero. -/
theorem fixedEnergyLimitMeasure_regular (F : ActualFunnelFamily) :
    IsFiniteMeasureOnCompacts (fixedEnergyLimitMeasure F) ∧
      NullSingletonClass (fixedEnergyLimitMeasure F) := by
  rw [fixedEnergyLimitMeasure_eq_intensity]
  exact ⟨original_energyIntensity_finiteOnCompacts 1 actual_model_energy_range,
    original_energyIntensity_nullSingleton 1 actual_model_energy_range⟩

end WP.V5.Stage1.FixedEnergy
