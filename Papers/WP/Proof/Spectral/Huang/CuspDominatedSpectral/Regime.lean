import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Actual
import Papers.WP.Proof.Local.DenseNonsimpleL1.Regime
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

/-- The paper's n-infinity, g=o(n) regime on the diverging-genus branch.
The reciprocal passage is proved only after both integers are eventually
positive. Fixed positive genus and sphere cases are separate obligations. -/
theorem actual_cusp_dominated_full_multiplicity_common_measure
    (hGraph : SourceGraphCertificates W) (b : HuangBump) :
    ∃! nu : Measure ActualOperator.LowEnergy, ∀ (gs ns : ℕ → ℕ),
      Tendsto gs atTop atTop →
      Tendsto ns atTop atTop →
      Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) →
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
  obtain ⟨nu, hnu, hUnique⟩ := actual_cusp_full_multiplicity_common_measure A B W D
    Top MI AC S RH hGraph b
  refine ⟨nu, ?_, ?_⟩
  · intro gs ns hg hn hr
    exact hnu gs ns hg (WP.V5.DenseNonsimpleL1.dense_ratio_of_cusp_regime gs ns hg hn hr)
  · intro mu hmu
    apply hUnique mu
    intro gs ns hg hd
    have hn := WP.V5.DenseSimple.cusps_tendsto gs ns hg hd
    have hr : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hd
    exact hmu gs ns hg hn hr

end WP.V5.Spectral.CuspDominated
