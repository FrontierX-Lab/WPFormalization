import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Physical
import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.PhysicalActual
import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Uniqueness

/-! RMK is reused on the produced positive smooth functional. This is
an OWN finite-Q reduction theorem; the final main consumer must discharge
the finite-Q premise by the proved actual supplier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.CuspDominated
open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit PositiveDensityRadon
open FullMultiplicity WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open PhysicalEnergy MeasureTheory Set Filter

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC RH

/-- The SAME actual closed-operator, full positive low-energy multiplicity
measure has one n-normalized Radon limit before ALL g-infinity cusp-dominated
sequences. Every stable proof is retained. There is no assumed mean, measure,
variance, finite-Q estimate or limit-family input. -/
theorem actual_cusp_full_multiplicity_common_measure
    (hGraph : SourceGraphCertificates W) (b : HuangBump) :
    ∃! nu : Measure ActualOperator.LowEnergy, ∀ (gs ns : ℕ → ℕ),
      Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
      ∀ F : CompactlySupportedContinuousMap ActualOperator.LowEnergy ℝ,
        (∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
          Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
            (∫ e, F e ∂ActualOperator.lowEnergyMeasure
              (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X)) /
                (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
          (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
            |(∫ e, F e ∂ActualOperator.lowEnergyMeasure
              (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X)) /
                (ns i : ℝ) - (∫ e, F e ∂nu)| ∂wpProbability G (gs i) (ns i)) < eps := by
  obtain ⟨nu, hnu, hUnique⟩ := actual_cusp_common_physical_measure A B W D Top MI AC S RH b
  refine ⟨nu, ?_, ?_⟩
  · intro gs ns hg hd
    have h := hnu gs ns hg hd
    refine ⟨h.1, h.2.1, ?_⟩
    intro F
    obtain ⟨hI, hL⟩ := h.2.2 F
    constructor
    · filter_upwards [hI] with i hi hs
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
    · intro eps heps
      filter_upwards [(tendsto_order.1 hL).2 eps heps] with i hi hs
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
  · intro mu hmu
    apply hUnique mu
    intro gs ns hg hd
    have h := hmu gs ns hg hd
    have hstable : ∀ᶠ i in atTop, WP.Stable (gs i) (ns i) := by
      filter_upwards [hg.eventually_ge_atTop 2] with i hi
      unfold WP.Stable
      omega
    refine ⟨h.1, h.2.1, ?_⟩
    intro F
    obtain ⟨hI, hL⟩ := h.2.2 F
    constructor
    · filter_upwards [hstable, hI] with i hs hi
      simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi hs
    · apply tendsto_order.2
      constructor
      · intro c hc
        filter_upwards with i
        exact hc.trans_le (integral_nonneg (fun _ => abs_nonneg _))
      · intro eps heps
        filter_upwards [hstable, hL eps heps] with i hs hi
        simpa only [actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi hs

end WP.V5.Spectral.CuspDominated
