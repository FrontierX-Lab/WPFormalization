import Papers.WP.Proof.Spectral.ActualSignedRadon.Density
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Literal continuous energy pushforward, locally finite at both ends.
These are ordinary actual measure constructors, not a global variation bound. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.ActualSignedRadon

/-- The same quadratic energy in the source continuous spectral integral. -/
def spectralEnergy (r : ℝ) : ℝ := 1/4+r^2

lemma spectralEnergy_continuous : Continuous spectralEnergy := by
  unfold spectralEnergy
  fun_prop

lemma spectralEnergy_map_locallyFinite (mu : Measure ℝ) [IsLocallyFiniteMeasure mu] :
    IsLocallyFiniteMeasure (mu.map spectralEnergy) := by
  refine ⟨fun x=>⟨Iio (x+1),Iio_mem_nhds (by linarith),?_⟩⟩
  rw [Measure.map_apply spectralEnergy_continuous.measurable measurableSet_Iio]
  have hs : spectralEnergy ⁻¹' Iio (x+1)⊆Icc (-(|x|+2)) (|x|+2) := by
    intro r hr
    have hr0 : 1/4+r^2<x+1 :=hr
    have hx : x≤|x|:=le_abs_self x
    have habs:0≤|x|:=abs_nonneg x
    have hsq:r^2≤(|x|+2)^2 := by nlinarith [sq_nonneg |x|]
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg r) (by positivity : 0≤|x|+2)).mp
    simpa only [sq_abs] using hsq
  exact (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top

/-- The actual pushforward of the given continuous real density's positive
measure. Negative parts are supplied as max(-d,0), never infinity subtraction. -/
def densityEnergyRadon (f : ℝ→ℝ) (hf : Continuous f) :
    WP.Probability.LocallyFiniteRadonMeasure ℝ := by
  let mu : Measure ℝ:=volume.withDensity (fun r=>ENNReal.ofReal (f r))
  let : IsLocallyFiniteMeasure mu:=IsLocallyFiniteMeasure.withDensity_ofReal hf
  let : IsLocallyFiniteMeasure (mu.map spectralEnergy):=spectralEnergy_map_locallyFinite mu
  exact ⟨mu.map spectralEnergy,inferInstance,inferInstance⟩

theorem densityEnergyRadon_measure (f : ℝ→ℝ) (hf : Continuous f) :
    (densityEnergyRadon f hf).toMeasure=
      (volume.withDensity (fun r=>ENNReal.ofReal (f r))).map spectralEnergy := rfl

end WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
