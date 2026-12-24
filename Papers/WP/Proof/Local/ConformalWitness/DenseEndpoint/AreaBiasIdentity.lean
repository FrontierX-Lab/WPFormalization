import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.AreaBias
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Identification of the actual area bias used for the new-area root law
in Appendix N.2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

/-- Biasing the surface law by its new area and then choosing a uniform
new-area point is exactly the normalized barycenter of the volume kernel.
The cancellation uses the actual surface area in both places. -/
theorem area_biased_barycenter_eq_normalized_new_volume
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (wp : ProbabilityMeasure Ω) (newVolume : Kernel Ω X)
    (hArea : ∀ᵐ s ∂(wp : Measure Ω),
      newVolume s Set.univ ≠ 0 ∧ newVolume s Set.univ ≠ ⊤) :
    let area (s : Ω) := newVolume s Set.univ
    let Z := ∫⁻ s, area s ∂(wp : Measure Ω)
    let uniformRoot (s : Ω) := (area s)⁻¹ • newVolume s
    uniformRoot ∘ₘ (Z⁻¹ • (wp : Measure Ω).withDensity area) =
      Z⁻¹ • (newVolume ∘ₘ (wp : Measure Ω)) := by
  intro area Z uniformRoot
  have hA : Measurable area := newVolume.measurable_coe MeasurableSet.univ
  have hRoot : Measurable uniformRoot := by
    apply Measure.measurable_of_measurable_coe
    intro A hM
    simp only [uniformRoot, Measure.smul_apply]
    change Measurable (fun s => (area s)⁻¹ * newVolume s A)
    exact hA.inv.mul (newVolume.measurable_coe hM)
  ext A hM
  have hRead : Measurable (fun s => uniformRoot s A) := (Measure.measurable_coe hM).comp hRoot
  rw [Measure.bind_apply hM hRoot.aemeasurable, Measure.smul_apply,
    Measure.bind_apply hM newVolume.aemeasurable, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hA hRead]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hArea] with s hs
  change area s * (uniformRoot s A) = newVolume s A
  rw [show uniformRoot s = (area s)⁻¹ • newVolume s from rfl,Measure.smul_apply]
  change area s * ((area s)⁻¹ * newVolume s A) = newVolume s A
  rw [← mul_assoc,ENNReal.mul_inv_cancel hs.1 hs.2,one_mul]

end WP.V5.Local.ConformalWitness.DenseEndpoint
