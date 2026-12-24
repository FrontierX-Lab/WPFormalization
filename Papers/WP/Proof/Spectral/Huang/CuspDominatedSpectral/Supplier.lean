import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Radon
import Papers.WP.Proof.Spectral.Huang.CuspScaleTrace.FiniteQ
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
include B W RH

/-- The finite-Q reduction is now discharged by the independently proved
actual n-scale trace/count supplier. No statistical result is a premise. -/
theorem actual_finite_Q_reduction (b : HuangBump) (psi : ℝ → ℝ)
    (hpsi : ExceptionalTest psi) : FiniteQReduction A S b psi := by
  intro d M hM
  exact DenseTransfer.actual_finite_Q_L1_transfer_on_cusp_scale G H A B W S RH
    b d (testQuotient psi) (testQuotient_exceptional psi hpsi) M hM

include D Top MI AC

/-- Actual multiplier Radon limit on the cusp scale, with no orbital or
finite-Q assumption. The original source data and multiplicities remain. -/
theorem actual_cusp_unique_multiplier_radon_L1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) :
    ∃! mu : Measure AboveOne, mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      ∀ phi : MultiplierTest,
        ((∫ x : AboveOne, phi x ∂mu) = cuspMultiplierValue S b gs ns phi) ∧
        (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          exceptionalStatistic S b X phi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |exceptionalStatistic S b X phi / (ns i : ℝ) - (∫ x : AboveOne, phi x ∂mu)|
            ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  exact source_cusp_unique_multiplier_radon_L1 A B W D Top MI AC S RH gs ns hg hd b
    (fun psi hpsi => actual_finite_Q_reduction A B W S RH b psi hpsi)

end WP.V5.Spectral.CuspDominated
