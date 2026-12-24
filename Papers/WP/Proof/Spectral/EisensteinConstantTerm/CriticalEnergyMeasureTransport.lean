import Papers.WP.Proof.Spectral.EisensteinConstantTerm.QuadraticEnergyChange
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The scalar continuous spectral measure uses the exact positive critical
parameter density before reflection to the full real line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Filter Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

attribute [local instance] Measure.Subtype.measureSpace

/-- The change of variables for the regular continuous part of the scalar
spectral measure is valid with an arbitrary countable exceptional set. -/
theorem critical_energy_weighted_measure_transport
    (U : Set ℝ) (hU : MeasurableSet U) (hAbove : U⊆Ioi (1/4:ℝ))
    (hExc : (Ioi (1/4:ℝ) \ U).Countable)
    (d p : ℝ→ℝ≥0∞)
    (hJac : ∀ r : ℝ, 0<r → ENNReal.ofReal (2*r)*d (criticalSpectralEnergy r)=p r) :
    Measure.map ((↑) : U→ℝ) ((volume : Measure U).withDensity (fun x => d x)) =
      Measure.map criticalSpectralEnergy ((volume.restrict (Ioi (0:ℝ))).withDensity p) := by
  classical
  have he : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  have hAE : U=ᵐ[(volume : Measure ℝ)] Ioi (1/4:ℝ) := by
    have hAvoid : (Ioi (1/4:ℝ) \ U)ᶜ∈ae (volume : Measure ℝ) := by
      rw [mem_ae_iff,compl_compl]
      exact hExc.measure_zero _
    filter_upwards [hAvoid] with x hx
    exact propext ⟨fun h => hAbove h,fun h => by by_contra hu; exact hx ⟨h,hu⟩⟩
  ext K hK
  rw [Measure.map_apply measurable_subtype_coe hK,Measure.map_apply he hK,
    withDensity_apply _ (hK.preimage measurable_subtype_coe),withDensity_apply _ (hK.preimage he),
    ←lintegral_indicator (hK.preimage measurable_subtype_coe),←lintegral_indicator (hK.preimage he)]
  have hInd (x : U) :
      (((↑) : U→ℝ) ⁻¹' K).indicator (fun y => d y) x=K.indicator d x := by
    by_cases hx : (x:ℝ)∈K <;> simp [hx]
  simp only [hInd]
  change (∫⁻ x : U, K.indicator d x ∂Measure.comap ((↑) : U→ℝ) volume) =
    ∫⁻ r in Ioi (0:ℝ), (criticalSpectralEnergy ⁻¹' K).indicator p r
  rw [lintegral_subtype_comap hU,Measure.restrict_congr_set hAE,
    critical_spectral_energy_lintegral]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ENNReal.ofReal (2*r)*K.indicator d (criticalSpectralEnergy r)=
    (criticalSpectralEnergy ⁻¹' K).indicator p r
  by_cases h : criticalSpectralEnergy r∈K
  · simpa only [indicator_of_mem h,indicator_of_mem (show r∈criticalSpectralEnergy ⁻¹' K from h)]
      using hJac r hr
  · rw [indicator_of_notMem h,indicator_of_notMem (show r∉criticalSpectralEnergy ⁻¹' K from h),mul_zero]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
