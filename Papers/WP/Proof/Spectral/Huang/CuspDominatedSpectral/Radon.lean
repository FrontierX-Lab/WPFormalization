import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Functional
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
open CriticalCountProof CriticalMeanProof PositiveDensityLimit PositiveDensityRadon
open MeasureTheory Set Filter

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC RH

/-- A genuine unique multiplier Radon measure, with actual spectral L1
and complete original multiplicities, from the explicit finite-Q OWN
reduction and the already proved full orbital L1. -/
theorem source_cusp_unique_multiplier_radon_L1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump)
    (hFinite : ∀ psi : ℝ → ℝ, ExceptionalTest psi → FiniteQReduction A S b psi) :
    ∃! mu : Measure AboveOne, mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,
        ((∫ x : AboveOne, phi x ∂mu) = cuspMultiplierValue S b gs ns phi) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X phi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X phi / (ns i : ℝ) - (∫ x : AboveOne, phi x ∂mu)|
            ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hpos⟩ := source_cusp_positive_linear_functional A B W D Top MI AC S RH
    gs ns hg hd b hFinite
  obtain ⟨mu,hmu,hmuLocal,hmuTest⟩ := positive_smooth_functional_has_radon L hpos
  refine ⟨mu,⟨hmu,hmuLocal,?_⟩,?_⟩
  · intro phi
    have he : (∫ x : AboveOne, phi x ∂mu) = cuspMultiplierValue S b gs ns phi :=
      (hmuTest phi).trans (hL phi)
    have hl := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b phi
      (hFinite phi (multiplier_test_exceptional phi))
    refine ⟨he,hl.2.1,?_⟩
    rw [he]
    exact hl.2.2
  · intro nu hnu
    let : IsLocallyFiniteMeasure mu := hmuLocal
    let : IsLocallyFiniteMeasure nu := hnu.2.1
    apply locally_finite_measure_eq_of_multiplier_tests nu mu
    intro phi
    exact (hnu.2.2 phi).1.trans ((hmuTest phi).trans (hL phi)).symm

end WP.V5.Spectral.CuspDominated
