import Papers.WP.Proof.Spectral.Huang.ActualPhysicalFamily.Whole

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.ActualCharacterization
open WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.BorderedSource WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.PositiveDensityLimit WP.V5.Spectral.PositiveDensitySequence
open WP.V5.Spectral.PhysicalEnergy WP.V5.Spectral.PhysicalFamily
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : HuangCarrierGeometry G H) (S : SpectralGeometry H)
  (RH : HuangSpectralRealization G H A S)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (hGraph : Wrappers.SourceGraphCertificates W)

/-- The original multiplier/actual convolution-polynomial formula for the
SAME physical family. The approximants retain their true support cutoff.
This is an output property, not a normal source or an assumed limit. -/
def Characterization
    (nu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy) : Prop :=
  ∀ (b : HuangBump) (d : HuangPolynomialData G H A b) (lam : PositiveDensity)
    (psi : MultiplierTest),
    Tendsto (approximationValue G H A b d lam.val psi) atTop
      (𝓝 (∫ E : ActualOperator.LowEnergy, psi (energyToAboveOne b E) ∂(nu lam).toMeasure))

include RH D

/-- Actual Cc convergence identifies the SAME physical family with the
pullback of the constructed multiplier measure. No zero-tail assertion is
used. The orbital prerequisite in this helper is discharged in the final head. -/
theorem same_family_characterization
    (nu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hnu : ActualFamilyProperty A B W hGraph nu)
    (hOrb : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop → ∀ lam : ℝ, 0 < lam →
      Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam) →
        actualOrbitalL1Target G H A gs ns lam) : Characterization A nu := by
  intro b d lam psi
  let gs := referenceGenus
  let ns := referenceCusps lam
  have hg : Tendsto gs atTop atTop := referenceGenus_tendsto
  have hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam.val) :=
    reference_density_tendsto lam
  have horb := hOrb gs ns hg lam.val lam.property hd
  have hp := eventual_actual_wp_probability G gs ns hg lam.val lam.property hd
  obtain ⟨mu,hmu,_⟩ := source_actual_continuous_multiplier_radon_L1 G H A S RH B W D
    gs ns hg lam.val lam.property hd horb b
  have hsm : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        exceptionalStatistic S b X phi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |exceptionalStatistic S b X phi/(gs i : ℝ)-(∫ x : AboveOne,phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
    intro phi
    have h := actual_expectation_tendsto_multiplier_value G H A S RH B W D
      gs ns hg lam.val lam.property hd horb b phi
    simpa only [hmu.2.2.2.1 phi] using h.2
  have hphys := physical_limit_from_multiplier S RH b gs ns mu hmu.2.1 hmu.2.2.1 hp hsm
  have heq : (nu lam).toMeasure = physicalMeasure b mu :=
    physical_limit_unique S gs ns hp _ _
      (actualFamily_to_sourceFamily A S RH B W hGraph nu hnu lam gs ns hg hd) hphys
  have hint : (∫ E : ActualOperator.LowEnergy,psi (energyToAboveOne b E) ∂(nu lam).toMeasure) =
      multiplierValue S b gs ns psi := by
    rw [heq]
    exact (physicalMeasure_integral b mu hmu.2.2.1 (fun x : AboveOne => psi x.val)).trans
      (hmu.2.2.2.1 psi)
  obtain ⟨d0,_hc,m,hm,hi,hlim⟩ := actual_smooth_spectral_Cauchy_of_orbital_L1
    G H A B W S RH D gs ns hg lam.val lam.property hd horb b psi
    (multiplier_test_exceptional psi)
  have hvalue := actual_expectation_tendsto_multiplier_value G H A S RH B W D
    gs ns hg lam.val lam.property hd horb b psi
  have hmval : m = multiplierValue S b gs ns psi :=
    L1_constant_unique (fun i => wpProbability G (gs i) (ns i)) _ hp hi m
      (multiplierValue S b gs ns psi) hlim hvalue.2.2
  change Tendsto (approximationValue G H A b d0 lam.val psi) atTop (𝓝 m) at hm
  rw [hint,←hmval]
  exact hm.congr (fun Q => approximation_value_cutoff_independent G H A b d0 d lam.val psi Q)

omit RH D in
/-- The printed characterization ALONE separates physical Radon measures.
The actual energy embedding retains zero and is proper on the original
half-open low-energy interval; no atom assumption is needed. -/
theorem characterization_unique (b : HuangBump) (d : HuangPolynomialData G H A b)
    (nu mu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hnu : Characterization A nu) (hmu : Characterization A mu) : nu = mu := by
  let emb := energyToAboveOne_isClosedEmbedding b
  let : LocallyCompactSpace AboveOne := isOpen_Ioi.locallyCompactSpace
  have hfinite (rho : WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy) :
      IsLocallyFiniteMeasure (rho.toMeasure.map (energyToAboveOne b)) := by
    let : IsLocallyFiniteMeasure rho.toMeasure := rho.locallyFinite
    let : IsFiniteMeasureOnCompacts (rho.toMeasure.map (energyToAboveOne b)) := by
      refine ⟨fun K hK => ?_⟩
      rw [Measure.map_apply emb.continuous.measurable hK.isClosed.measurableSet]
      exact (emb.isCompact_preimage hK).measure_lt_top
    infer_instance
  funext lam
  apply radon_measure_ext
  apply emb.measurableEmbedding.map_injective
  let : IsLocallyFiniteMeasure ((nu lam).toMeasure.map (energyToAboveOne b)) := hfinite (nu lam)
  let : IsLocallyFiniteMeasure ((mu lam).toMeasure.map (energyToAboveOne b)) := hfinite (mu lam)
  apply WP.V5.Spectral.PositiveDensityRadon.locally_finite_measure_eq_of_multiplier_tests
  intro psi
  rw [emb.measurableEmbedding.integral_map,emb.measurableEmbedding.integral_map]
  exact tendsto_nhds_unique (hnu b d lam psi) (hmu b d lam psi)

variable (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
include Top MI AC

/-- One and the SAME actual vaguely continuous physical family has the
printed full Omega characterization for every admissible multiplier. The
orbital theorem is supplied internally. No no-atom-at-zero claim is made. -/
theorem actual_physical_family_with_characterization (b0 : HuangBump) :
    ∃! nu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous nu ∧ ActualFamilyProperty A B W hGraph nu ∧ Characterization A nu := by
  obtain ⟨nu,hnu,hunique⟩ :=
    WP.V5.Spectral.ActualPhysicalFamily.actual_physical_family_vague_continuous_uniform_complete
      A B W D Top MI AC S RH hGraph b0
  refine ⟨nu,⟨hnu.1,hnu.2.1,?_⟩,?_⟩
  · exact same_family_characterization A S RH B W D hGraph nu hnu.2.1
      (fun gs ns hg lam hlam hd =>
        WP.V5.Spectral.ActualPhysicalFamily.actual_orbital_l1_supplier
          A B W D Top MI AC gs ns hg lam hlam hd)
  · intro mu hmu
    funext lam
    apply radon_measure_ext
    have hp := eventual_actual_wp_probability G referenceGenus (referenceCusps lam)
      referenceGenus_tendsto lam.val lam.property (reference_density_tendsto lam)
    exact physical_limit_unique S referenceGenus (referenceCusps lam) hp _ _
      (actualFamily_to_sourceFamily A S RH B W hGraph mu hmu.2.1 lam _ _
        referenceGenus_tendsto (reference_density_tendsto lam))
      (actualFamily_to_sourceFamily A S RH B W hGraph nu hnu.2.1 lam _ _
        referenceGenus_tendsto (reference_density_tendsto lam))

end WP.V5.Spectral.ActualCharacterization
