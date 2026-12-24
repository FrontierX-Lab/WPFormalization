import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEnergyMeasureTransport
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Passing from the positive parameter to the full real critical line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Filter Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Reflection gives the full real critical line with half the density
of the positive parameter part of the same energy measure. -/
theorem critical_energy_measure_of_even_density
    (q : ℝ→ℝ≥0∞) (hq : Measurable q) (hEven : ∀ᵐ r : ℝ, q (-r)=q r) :
    Measure.map criticalSpectralEnergy ((volume.restrict (Ioi (0:ℝ))).withDensity (fun r => 2*q r)) =
      Measure.map criticalSpectralEnergy ((volume : Measure ℝ).withDensity q) := by
  classical
  have he : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  ext K hK
  let B := criticalSpectralEnergy ⁻¹' K
  have hB : MeasurableSet B := hK.preimage he
  let f := B.indicator q
  have hf : Measurable f := hq.indicator hB
  have hInd : B.indicator (fun r => 2*q r)=(fun r => 2*f r) := by
    ext r
    by_cases hr : r∈B <;> simp [f,hr]
  rw [Measure.map_apply he hK,Measure.map_apply he hK,withDensity_apply _ hB,withDensity_apply _ hB,
    ←lintegral_indicator hB,←lintegral_indicator hB,hInd,lintegral_const_mul _ hf]
  have hAE : ∀ᵐ r : ℝ, f (-r)=f r := by
    filter_upwards [hEven] with r hr
    have hEnergy : criticalSpectralEnergy (-r)=criticalSpectralEnergy r := by
      unfold criticalSpectralEnergy
      ring
    have hm : -r∈B ↔ r∈B := by
      change criticalSpectralEnergy (-r)∈K ↔ criticalSpectralEnergy r∈K
      rw [hEnergy]
    change B.indicator q (-r)=B.indicator q r
    by_cases hrB : r∈B
    · rw [indicator_of_mem (hm.mpr hrB),indicator_of_mem hrB,hr]
    · rw [indicator_of_notMem (fun h => hrB (hm.mp h)),indicator_of_notMem hrB]
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
    (s:=Iio (0:ℝ)) measurableSet_Iio hf
  have hPre : (fun r : ℝ => -r) ⁻¹' Iio (0:ℝ)=Ioi (0:ℝ) := by ext r; simp
  rw [hPre] at hNeg
  have hEq : (∫⁻ r in Ioi (0:ℝ), f r) = ∫⁻ r in Iio (0:ℝ), f r :=
    (lintegral_congr_ae (ae_restrict_of_ae hAE)).symm.trans hNeg
  have hSplit := lintegral_add_compl (μ:=(volume : Measure ℝ)) f (measurableSet_Ioi (a:=0))
  rw [compl_Ioi,←restrict_Iio_eq_restrict_Iic,←hEq,←two_mul] at hSplit
  exact hSplit

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
