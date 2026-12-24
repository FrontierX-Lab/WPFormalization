import Papers.WP.Proof.Spectral.Huang.AmbientCuspCharacterization.Definition
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.CharacterizationUnique
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveLowTail.Source
import Papers.WP.Proof.Spectral.Huang.AmbientZeroAtom.Source

noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Spectral.JointCompletion
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open CriticalCountProof CriticalMeanProof PhysicalEnergy PhysicalFamily CuspDominated
open AmbientPositive AmbientCuspCharacterization MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported

/-- Fixed full joint target for the positive-density theorem, the universal
cusp theorem and the WHOLE low-tail proposition. This is a statement, not
an assumed source field and not its own proof. Source proves it separately. -/
def SpectralJointTarget
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (_D : ClassicalBorderedWPSource W M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (_MI : MirzakhaniIntegration G H Top)
    (_AC : AmbientCurveCompatibility A Top)
    (S : SpectralGeometry H) (_RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (_b : HuangBump) : Prop :=
  ∃ nu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
  ∃ nuInf : WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
    ((Continuous nu ∧ AmbientActualFamilyProperty A B W hGraph nu ∧
      ∀ (F : C_c(ActualOperator.LowEnergy, ℝ)) (K : Set PositiveDensity), IsCompact K →
        ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, 3 ≤ N ∧
          ∀ g : ℕ, N ≤ g → ∀ n : ℕ, ∀ hs : WP.Stable g n,
            ∀ lam ∈ K, (n : ℝ)/(g : ℝ) = lam.val →
              (∫ X : G.Moduli g n (fun _=>0),
                |(∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
                  (hGraph g n hs X))/(g : ℝ) - (∫ e, F e ∂(nu lam).toMeasure)|
                ∂wpProbability G g n) < eps) ∧ AmbientCharacterization M nu) ∧
    (∀ other : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      AmbientCharacterization M other → other = nu) ∧
    ((∀ (gs ns : ℕ → ℕ), Tendsto ns atTop atTop →
        Tendsto (fun i => (gs i : ℝ)/(ns i : ℝ)) atTop (𝓝 0) →
        CuspPhysicalLimitAt S gs ns nuInf.toMeasure) ∧
      (∀ other : Measure ActualOperator.LowEnergy,
        CuspPhysicalLimitAt S (fun i=>i+3) (fun i=>(i+3)^2) other →
        nuInf.toMeasure = other)) ∧
    (∀ (gs ns : ℕ → ℕ), Tendsto ns atTop atTop →
      Tendsto (fun i => (gs i : ℝ)/(ns i : ℝ)) atTop (𝓝 0) →
      nuInf.toMeasure.Regular ∧ IsLocallyFiniteMeasure nuInf.toMeasure ∧
      ∀ F : C_c(ActualOperator.LowEnergy, ℝ),
        (∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
          Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0) =>
            (∫ e, F e ∂ActualOperator.lowEnergyMeasure
              (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X))/(ns i : ℝ))
            (wpProbability G (gs i) (ns i))) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop, ∀ hs : WP.Stable (gs i) (ns i),
          (∫ X : G.Moduli (gs i) (ns i) (fun _=>0),
            |(∫ e, F e ∂ActualOperator.lowEnergyMeasure
              (sourceLift W (gs i) (ns i) hs X).group (hGraph (gs i) (ns i) hs X))/(ns i : ℝ) -
                (∫ e, F e ∂nuInf.toMeasure)| ∂wpProbability G (gs i) (ns i)) < eps) ∧
    CuspCharacterization M nuInf ∧
    (∀ other : WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      CuspCharacterization M other → other = nuInf) ∧
    Tendsto (fun lam : PositiveDensity =>
      WP.Probability.LocallyFiniteRadonMeasure.scale ActualOperator.LowEnergy
        (NNReal.mk (lam.val⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam)) atTop (𝓝 nuInf) ∧
    (nuInf.toMeasure {e | e.val=0} = 0 ∧
      ∀ lam : PositiveDensity, (nu lam).toMeasure {e | e.val=0} = 0) ∧
    ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1/4 ∧
      ∀ alpha : ℝ, 0 < alpha → ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ,
        (∀ (g n : ℕ) (hs : WP.Stable g n), (g : ℝ) ≤ alpha*(n : ℝ) → n0 ≤ n →
          ∀ t : ℝ, 0 < t → t ≤ t0 →
            Measurable (fun X : G.Moduli g n (fun _=>0) =>
              ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
                {e | e.val ≤ t}) ∧
            Integrable (fun X : G.Moduli g n (fun _=>0) =>
              (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
                {e | e.val ≤ t}).toReal) (wpProbability G g n) ∧
            (∫ X : G.Moduli g n (fun _=>0),
              (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
                {e | e.val ≤ t}).toReal ∂wpProbability G g n) ≤ C*(n : ℝ)*Real.sqrt t ∧
            (∫⁻ X : G.Moduli g n (fun _=>0),
              ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
                {e | e.val ≤ t} ∂wpProbability G g n) ≤ ENNReal.ofReal (C*(n : ℝ)*Real.sqrt t)) ∧
        (∀ lam : PositiveDensity, 1/alpha ≤ lam.val → ∀ t : ℝ, 0 ≤ t → t ≤ t0 →
          ((ENNReal.ofReal lam.val)⁻¹ • (nu lam).toMeasure) {e | e.val ≤ t} ≤
            ENNReal.ofReal (C*Real.sqrt t)) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ t0 →
          nuInf.toMeasure {e | e.val ≤ t} ≤ ENNReal.ofReal (C*Real.sqrt t))

end WP.V5.Spectral.JointCompletion
