import Papers.WP.Proof.Spectral.FixedEnergy.SublinearContinuousMean
import Papers.WP.Proof.Spectral.FixedEnergy.SublinearIntensity
import Papers.WP.Proof.Spectral.Huang.ActualEta.Identification
import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.PhysicalActual
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Dictionary

/-! Appendix V.2 for the actual positive spectrum, with the original model
intensity and continuous compact tests all the way to zero energy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Stage1.FixedEnergy
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource WP.V5.Spectral.PhysicalEnergy
open WP.V5.Spectral.ModelDistribution WP.V5.Spectral.NormalQuadraticWaist WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeFullAssembly WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open Set Filter MeasureTheory Real
open scoped _root_.Topology CompactlySupported ENNReal

/-- The waist intensity on positive lengths, expressed on the real line. -/
theorem fixed_waist_pushforward_half :
    fixedEnergyWaistMeasure.map (fun s : Waist => s.val) =
      (2 : ℝ≥0∞)⁻¹ • physicalWaistWeightMeasure := by
  ext B hB
  have hSub : Measurable (fun s : Waist => s.val) := measurable_subtype_coe
  rw [Measure.map_apply hSub hB, fixedEnergyWaistMeasure_eq_density,
    withDensity_apply _ (hB.preimage hSub), Measure.smul_apply, smul_eq_mul]
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (sinh (s / 2) / (8 * Real.pi ^ 2))
  have he := setLIntegral_subtype (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
    measurableSet_Ioi ((fun s : Waist => s.val) ⁻¹' B) f
  change (∫⁻ s : Waist in (fun s : Waist => s.val) ⁻¹' B, f s.val
    ∂(volume : Measure ℝ).comap (fun s : Waist => s.val)) = _ at he
  rw [he]
  change (∫⁻ s in ((fun s : Waist => s.val) '' ((fun s : Waist => s.val) ⁻¹' B)), f s) = _
  have himg : ((fun s : Waist => s.val) '' ((fun s : Waist => s.val) ⁻¹' B)) = B ∩ Ioi 0 := by
    ext s
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.property⟩
    · rintro ⟨hs,hpos⟩
      exact ⟨⟨s,hpos⟩,hs,rfl⟩
  rw [himg, physicalWaistWeightMeasure, withDensity_apply _ hB, Measure.restrict_restrict hB]
  rw [← lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ioi)] with s hs
  change f s = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (sinh (s / 2) / (4 * Real.pi ^ 2))
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by norm_num [ENNReal.ofReal_div_of_pos]]
  rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
  dsimp only [f]
  congr 1
  ring

/-- Prop. 15.5 identifies the exact quadratic contribution, with its
factor one half, with (19.1) on the physical interval including zero. -/
theorem fixed_energy_canonical_measure_eq {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b) :
    physicalMeasure b ((2 : ℝ≥0∞)⁻¹ • V.eta) = fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) := by
  let eb := (energyToAboveOne_isClosedEmbedding b).measurableEmbedding
  let ei : MeasurableEmbedding (fun x : AboveOne => x.val) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hsm : ((2 : ℝ≥0∞)⁻¹ • V.eta) {x : AboveOne | huangMultiplierA b < x.val} = 0 := by
    rw [Measure.smul_apply, V.supported, smul_zero]
  have hβ : Measurable (fixedEnergyToSpectrum (SchulzeExact.positiveFamily F)) := by
    rw [fixedEnergyToSpectrum_eq]
    exact (WP.V5.Stage1.PantsEnergy.waistToEnergy_continuous actual_model_energy_range).measurable
  have hPoint : ((fun x : AboveOne => x.val) ∘ energyToAboveOne b) ∘
      fixedEnergyToSpectrum (SchulzeExact.positiveFamily F) = (modelPoint b) ∘ (fun s : Waist => s.val) := by
    funext s
    simp only [Function.comp_apply, fixedEnergyToSpectrum_eq, energyToAboveOne_apply]
    exact (model_point_eq_exceptional_multiplier b s.val).symm
  have h := ActualEta.source_actual_exceptional_model_identification G H A b V B W D F BG J PC
  change V.measureOnReal = physicalModelMultiplierMeasure b at h
  apply (ei.comp eb).map_injective
  rw [← Measure.map_map ei.measurable eb.measurable, physicalMeasure_map b _ hsm,
    Measure.map_smul _ ei.measurable.aemeasurable]
  change (2 : ℝ≥0∞)⁻¹ • V.measureOnReal =
    (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F)).map ((fun x : AboveOne => x.val) ∘ energyToAboveOne b)
  rw [h, ActualEta.physical_model_multiplier_eq_map, fixedEnergyLimitMeasure,
    Measure.map_map (ei.measurable.comp eb.measurable) hβ, hPoint,
    ← Measure.map_map (model_point_continuous b).measurable measurable_subtype_coe,
    fixed_waist_pushforward_half, Measure.map_smul _ (model_point_continuous b).measurable.aemeasurable]

/-- Evaluation on the entire positive discrete spectrum with its actual
closed-operator multiplicities. At unstable indices the sequence is
totalized by zero, which has no effect on the limit. -/
def actualPositiveEnergyTest {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    {B : SourceBundle A.ambient A.complete_domain} (W : ClassicalWPSource B)
    (hGraph : Wrappers.SourceGraphCertificates W) (g n : ℕ)
    (X : G.Moduli g n (fun _ => 0)) (f : C_c(ActualOperator.LowEnergy,ℝ)) : ℝ :=
  if hs : Stable g n then
    ∫ t, f t ∂ActualOperator.lowEnergyMeasure
      (Wrappers.sourceLift W g n hs X).group (hGraph g n hs X)
  else 0

/-- Equivalent cusp-to-genus condition for the saddle cutoff. -/
theorem sublinear_ratio_of_density (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hSub : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (g i : ℝ) / (n i + 1 : ℝ)) atTop atTop := by
  have hinv : Tendsto (fun i => 1 / (g i : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg) :
        Tendsto ((fun x : ℝ => x⁻¹) ∘ fun i => (g i : ℝ)) atTop (𝓝 0))
  have hden : Tendsto (fun i => (n i + 1 : ℝ) / (g i : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hSub.add hinv
  apply tendsto_atTop.mpr
  intro x
  let y := max 1 x
  have hy : 0 < y := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [hg.eventually (eventually_ge_atTop 1),
    hden.eventually (eventually_lt_nhds (show 0 < 1 / y by positivity))] with i hg1 hi
  have hgi : 0 < (g i : ℝ) := by exact_mod_cast (show 0 < g i by omega)
  have hsi : 0 < (n i + 1 : ℝ) := by positivity
  apply (le_max_right 1 x).trans
  apply (le_div_iff₀ hsi).mpr
  have hb := (lt_div_iff₀ hy).mp hi
  have hb' : (y * (n i + 1 : ℝ)) / (g i : ℝ) < 1 := by
    simpa only [mul_comm _ y, mul_div_assoc] using hb
  exact ((div_lt_iff₀ hgi).mp hb').le.trans_eq (one_mul _)

private theorem cusp_count_of_supercritical (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hSuper : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop atTop) :
    Tendsto n atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hg.eventually (eventually_ge_atTop 1), hSuper.eventually (eventually_ge_atTop (N:ℝ))]
    with i hg1 hi
  have hgi : (1 : ℝ) ≤ g i := by exact_mod_cast hg1
  have hs : (1 : ℝ) ≤ sqrt (g i : ℝ) := by simpa using Real.sqrt_le_sqrt hgi
  have hn0 : 0 ≤ (n i : ℝ) := Nat.cast_nonneg _
  have h := hi.trans (div_le_self hn0 hs)
  exact_mod_cast h

/-- The normalized fixed-window expected measure holds whenever the cusp
count grows and its density tends to zero. This also supplies the relative
rare-window trace in Appendix K. -/
theorem actual_fixed_energy_expected_spectrum_of_sublinear_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hGraph : Wrappers.SourceGraphCertificates W)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hn : Tendsto n atTop atTop)
    (hSub : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy,ℝ)) :
    (∀ᶠ i in atTop, Integrable
      (fun X => actualPositiveEnergyTest W hGraph (g i) (n i) X f / ((n i : ℝ)^2 / g i))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X, actualPositiveEnergyTest W hGraph (g i) (n i) X f /
      ((n i : ℝ)^2 / g i) ∂wpProbability G (g i) (n i))
      atTop (𝓝 (∫ E, f E ∂fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F))) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := NormalSourceMean.exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d
  obtain ⟨φ,hφ⟩ := physical_continuous_test_extension b f
  have hτ := sublinear_ratio_of_density g n hg hSub
  have h := NormalSourceMean.sublinear_exceptional_continuous_mean G H A B W D S R b d V
    g n hg hn hτ φ
  have hS : ((2 : ℝ≥0∞)⁻¹ • V.eta) {x : AboveOne | huangMultiplierA b < x.val} = 0 := by
    rw [Measure.smul_apply, V.supported, smul_zero]
  have hI := physicalMeasure_integral b ((2 : ℝ≥0∞)⁻¹ • V.eta) hS (φ : AboveOne → ℝ)
  rw [fixed_energy_canonical_measure_eq G H A B W D F BG J PC b V] at hI
  simp only [hφ] at hI
  have hStable : ∀ᶠ i in atTop, Stable (g i) (n i) := by
    filter_upwards [hg.eventually (eventually_ge_atTop 2)] with i hi
    unfold Stable
    omega
  have hStat (i : ℕ) (hi : Stable (g i) (n i)) (X : G.Moduli (g i) (n i) (fun _ => 0)) :
      exceptionalStatistic S b X (rayZeroExtend φ) =
        actualPositiveEnergyTest W hGraph (g i) (n i) X f := by
    rw [sourceEnergyStatistic_extension S b X f φ hφ, actualPositiveEnergyTest, dite_eq_left hi,
      FullMultiplicity.actual_integral_eq_original_energy_statistic S A R B W hGraph]
  constructor
  · filter_upwards [h.1,hStable] with i hi hs
    simpa only [hStat i hs] using hi
  · rw [hI]
    apply h.2.congr'
    filter_upwards [hStable] with i hs
    simp only [hStat i hs]

/-- Equation (V.2) of the author-revised v5 manuscript. The WP expectation
of the original normalized positive, full-multiplicity low-spectrum
measure converges vaguely to the actual funnel pushforward (19.1).
All continuous compact energy tests are allowed, including those nonzero
at energy zero, and the constant eigenmode was excluded before testing. -/
theorem actual_fixed_energy_expected_spectrum {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (hGraph : Wrappers.SourceGraphCertificates W)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (g n : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hSuper : Tendsto (fun i => (n i : ℝ) / sqrt (g i : ℝ)) atTop atTop)
    (hSub : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy,ℝ)) :
    (∀ᶠ i in atTop, Integrable
      (fun X => actualPositiveEnergyTest W hGraph (g i) (n i) X f / ((n i : ℝ)^2 / g i))
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i => ∫ X, actualPositiveEnergyTest W hGraph (g i) (n i) X f /
      ((n i : ℝ)^2 / g i) ∂wpProbability G (g i) (n i))
      atTop (𝓝 (∫ E, f E ∂fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F))) := by
  exact actual_fixed_energy_expected_spectrum_of_sublinear_cusps G H A B W D S R hGraph
    F BG J PC b g n hg (cusp_count_of_supercritical g n hg hSuper) hSub f

end WP.V5.Stage1.FixedEnergy
