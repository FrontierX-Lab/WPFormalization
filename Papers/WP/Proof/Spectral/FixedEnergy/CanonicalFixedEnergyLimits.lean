import Papers.WP.Proof.Spectral.FixedEnergy.LiteralPantsAndSpectrum

/-! The fixed-energy target measure expressed by the pushforward in (19.1).
The identification with the literal operator bottom is used in the proofs. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter MeasureTheory
open scoped ENNReal CompactlySupported _root_.Topology

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelLongWaist
open WP.V5.Stage1.LocalizedLowerCount

/-- The positive-waist measure pushed forward by the explicit model energy,
viewed on the paper's interval `[0, 1/4)`. -/
def fixedEnergyModelMeasure : Measure ActualOperator.LowEnergy :=
  (fixedEnergyWaistMeasure.map (fun s : Waist => modelEnergy s.val)).comap Subtype.val

/-- The scalar pushforward is exactly the pushforward by the actual spectral
bottom of the specified funnel family. -/
theorem fixedEnergyModelMeasure_eq_funnel (F : ActualFunnelFamily) :
    fixedEnergyModelMeasure = fixedEnergyLimitMeasure F := by
  have hMeas : Measurable (fixedEnergyToSpectrum F) := by
    rw [fixedEnergyToSpectrum_eq]
    exact (WP.V5.Stage1.PantsEnergy.waistToEnergy_continuous actual_model_energy_range).measurable
  have hScalar : (fun s : Waist => modelEnergy s.val) =
      (Subtype.val : ActualOperator.LowEnergy → ℝ) ∘ fixedEnergyToSpectrum F := by
    funext s
    exact (actual_funnel_spectral_bottom F s).symm
  rw [fixedEnergyModelMeasure, hScalar, ← Measure.map_map measurable_subtype_coe hMeas]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_Ico :
    MeasurableSet (Ico (0 : ℝ) (1 / 4)))).comap_map _

/-- The measure in (19.1), evaluated on a measurable set in the physical energy interval. -/
theorem fixedEnergyModelMeasure_apply (B : Set ActualOperator.LowEnergy) (hB : MeasurableSet B) :
    fixedEnergyModelMeasure B =
      ∫⁻ s in {s : Waist | modelEnergy s.val ∈ (Subtype.val '' B)},
        ENNReal.ofReal (Real.sinh (s.val / 2) / (8 * Real.pi ^ 2))
        ∂(volume : Measure ℝ).comap (fun s : Waist => s.val) := by
  let e : ActualOperator.LowEnergy → ℝ := Subtype.val
  have hEmbedding : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hEnergy : Measurable (fun s : Waist => modelEnergy s.val) :=
    hEmbedding.measurable.comp
      (WP.V5.Stage1.PantsEnergy.waistToEnergy_continuous actual_model_energy_range).measurable
  have hImage : MeasurableSet (e '' B) := hEmbedding.measurableSet_image.mpr hB
  rw [fixedEnergyModelMeasure, hEmbedding.comap_apply, Measure.map_apply hEnergy hImage,
    fixedEnergyWaistMeasure_eq_density, withDensity_apply _ (hEnergy hImage)]
  rfl

theorem fixedEnergyModelMeasure_regular :
    IsFiniteMeasureOnCompacts fixedEnergyModelMeasure ∧
      NullSingletonClass fixedEnergyModelMeasure := by
  rw [fixedEnergyModelMeasure_eq_funnel literalFunnelFamily]
  exact fixedEnergyLimitMeasure_regular literalFunnelFamily

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
  {B : SourceBundle A.ambient A.complete_domain}
  (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
  (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
  (n : ℕ → ℕ)
  (hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
  (hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)

include D Cuts MI hSub hFast in
/-- Equation (V.3) with the original pants count and the explicit pushforward
of (19.1). -/
theorem canonical_fixed_energy_pants_L2 (t : ActualOperator.LowEnergy) :
    (∀ᶠ g in atTop, MemLp (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ) ^ 2 / g)) 2 (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ) ^ 2 / g) -
        (fixedEnergyModelMeasure (Iic t)).toReal) ^ 2 ∂wpProbability G g (n g))
      atTop (𝓝 0) := by
  rw [fixedEnergyModelMeasure_eq_funnel literalFunnelFamily]
  exact literal_pants_energy_count_L2 W T AC D Cuts MI n hSub hFast t

include D Cuts MI hSub hFast RG S RH in
/-- Theorem 19.1, including the mean and probability limits, with `ν*`
presented directly by the normalized model-energy pushforward. -/
theorem canonical_fixed_energy_compact_L1 (f : C_c(ActualOperator.LowEnergy, ℝ)) :
    let d (g : ℕ) := (n g : ℝ) ^ 2 / g
    let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
      actualPositiveEnergyTest W (closed_source_graph_certificates W) g (n g) X f / d g
    (∀ᶠ g in atTop, Integrable (Z g) (wpProbability G g (n g))) ∧
      Tendsto (fun g => ∫ X, |Z g X - ∫ e, f e ∂fixedEnergyModelMeasure|
        ∂wpProbability G g (n g)) atTop (𝓝 0) ∧
      Tendsto (fun g => ∫ X, Z g X ∂wpProbability G g (n g))
        atTop (𝓝 (∫ e, f e ∂fixedEnergyModelMeasure)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun g => wpProbability G g (n g)
        {X | ε < |Z g X - ∫ e, f e ∂fixedEnergyModelMeasure|}) atTop (𝓝 0)) := by
  simpa only [fixedEnergyModelMeasure_eq_funnel literalFunnelFamily] using
    literal_fixed_energy_compact_L1 W T AC D Cuts MI n hSub hFast RG S RH f

include D S RH in
/-- Equation (V.2) on the original positive spectrum, with the explicit
model-energy pushforward on the same energy interval. -/
theorem canonical_fixed_energy_expected_spectrum (g m : ℕ → ℕ)
    (hg : Tendsto g atTop atTop)
    (hSuper : Tendsto (fun i => (m i : ℝ) / Real.sqrt (g i : ℝ)) atTop atTop)
    (hDensity : Tendsto (fun i => (m i : ℝ) / (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy, ℝ)) :
    (∀ᶠ i in atTop, Integrable
      (fun X => actualPositiveEnergyTest W (closed_source_graph_certificates W)
        (g i) (m i) X f / ((m i : ℝ) ^ 2 / g i))
      (wpProbability G (g i) (m i))) ∧
    Tendsto (fun i => ∫ X, actualPositiveEnergyTest W (closed_source_graph_certificates W)
      (g i) (m i) X f / ((m i : ℝ) ^ 2 / g i) ∂wpProbability G (g i) (m i))
      atTop (𝓝 (∫ e, f e ∂fixedEnergyModelMeasure)) := by
  rw [fixedEnergyModelMeasure_eq_funnel literalFunnelFamily]
  exact literal_fixed_energy_expected_spectrum G H A B W D S RH g m hg hSuper hDensity f

end WP.V5.Stage1.FixedEnergy
