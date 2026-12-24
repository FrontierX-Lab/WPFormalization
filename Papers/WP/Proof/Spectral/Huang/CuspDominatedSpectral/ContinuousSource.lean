import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Support
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Continuous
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
open PhysicalEnergy MeasureTheory Set Filter

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC RH

/-- Unique actual n-normalized multiplier Radon limit for ALL Cc tests,
with the endpoint a retained and no statistical limit assumptions. -/
theorem actual_cusp_continuous_multiplier_radon_L1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) :
    ∃! mu : Measure AboveOne, mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      mu {x : AboveOne | huangMultiplierA b < x.val} = 0 ∧
      (∀ phi : MultiplierTest,
        (∫ x : AboveOne, phi x ∂mu) = cuspMultiplierValue S b gs ns phi) ∧
      ∀ f : CompactlySupportedContinuousMap AboveOne ℝ,
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X (rayZeroExtend f) / (ns i : ℝ))
            (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X (rayZeroExtend f) / (ns i : ℝ) -
            (∫ x : AboveOne, f x ∂mu)| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨mu, hmu, _hUnique⟩ := actual_cusp_unique_multiplier_radon_L1 A B W D Top MI AC
    S RH gs ns hg hd b
  let : IsLocallyFiniteMeasure mu := hmu.2.1
  have hTests : ∀ phi : MultiplierTest,
      (∫ x : AboveOne, phi x ∂mu) = cuspMultiplierValue S b gs ns phi :=
    fun phi => (hmu.2.2 phi).1
  have hSupport := multiplier_supported_upper_of_tests b mu
    (fun phi hphi => (hTests phi).trans (cusp_upper_cutoff_value_zero S b gs ns phi hphi))
  have hProb : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [eventual_cusp_domain gs ns hg hd] with i hi
    exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) hi.2.1
  refine ⟨mu, ⟨hmu.1, hmu.2.1, hSupport, hTests, ?_⟩, ?_⟩
  · intro f
    exact scaled_continuous_ray_L1_of_actual_smooth_L1 S RH b gs ns
      (fun i => (ns i : ℝ)) (fun i => Nat.cast_nonneg _) mu hProb
      (fun phi => ⟨(hmu.2.2 phi).2.1, (hmu.2.2 phi).2.2⟩) f
  · intro nu hnu
    let : IsLocallyFiniteMeasure nu := hnu.2.1
    apply locally_finite_measure_eq_of_multiplier_tests nu mu
    intro phi
    exact (hnu.2.2.2.1 phi).trans (hTests phi).symm

end WP.V5.Spectral.CuspDominated
