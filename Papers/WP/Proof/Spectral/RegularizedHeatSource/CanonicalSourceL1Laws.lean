import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSourceObservables
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceDerivativeL1
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSignedFunctional

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral
open WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

include hE in
theorem canonical_wp_regularized_spectral_heat_L1
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (z : ℂ) (hz : 0 < z.re) :
    ∃ limit : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 limit) ∧
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        canonicalWpRegularizedHeat W hGraph E X z / (ns i : ℂ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        ‖canonicalWpRegularizedHeat W hGraph E X z / (ns i : ℂ) -
          (((2*Real.pi*(1+2*θ) : ℝ) : ℂ)*hyperbolicPlaneHeatDensity z + limit)‖
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  simpa only [actualWpRegularizedHeat_eq_canonical] using
    actual_wp_regularized_spectral_heat_L1 W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate z hz

include hE in
theorem canonical_wp_regularized_heat_compact_L1
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (K : Set ℂ) (hK : IsCompact K) (hKre : ∀ z ∈ K, 0 < z.re) :
    ContinuousOn (wpRegularizedHeatLimit M θ) K ∧
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        sSup ((fun z => dist (canonicalWpRegularizedHeat W hGraph E X z / (ns i : ℂ))
          (wpRegularizedHeatLimit M θ z)) '' K)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        sSup ((fun z => dist (canonicalWpRegularizedHeat W hGraph E X z / (ns i : ℂ))
          (wpRegularizedHeatLimit M θ z)) '' K) ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  simpa only [actualWpRegularizedHeat_eq_canonical] using
    actual_wp_regularized_heat_compact_L1 W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate K hK hKre

include hE in
theorem canonical_wp_regularized_heat_derivative_compact_L1
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (K : Set ℂ) (hK : IsCompact K) (hKre : ∀ z ∈ K, 0 < z.re) (q : ℕ) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      sSup ((fun z => ‖iteratedDeriv q (fun w => canonicalWpRegularizedHeat W hGraph E X w/(ns i:ℂ)) z -
        iteratedDeriv q (wpRegularizedHeatLimit M θ) z‖) '' K)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      sSup ((fun z => ‖iteratedDeriv q (fun w => canonicalWpRegularizedHeat W hGraph E X w/(ns i:ℂ)) z -
        iteratedDeriv q (wpRegularizedHeatLimit M θ) z‖) '' K) ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 0) := by
  simpa only [actualWpRegularizedHeat_eq_canonical] using
    actual_wp_regularized_heat_derivative_compact_L1 W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate K hK hKre q

include hE in
theorem canonical_wp_exists_unique_signed_radon_limit
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)) :
    ∃! σ : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0,
      ∀ F : C_c(ℝ≥0,ℝ), WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F = wpCompactSignedLimit M θ F ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |canonicalWpCompactSigned W hGraph E X F/(ns i:ℝ) -
          WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  simpa only [actualWpCompactSigned_eq_canonical] using
    actual_wp_exists_unique_signed_radon_limit W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate

include hE in
theorem canonical_wp_compact_signed_expectation_tendsto
    (T : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A T)
    (MI : MirzakhaniIntegration G H T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (F : C_c(ℝ≥0,ℝ)) :
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      canonicalWpCompactSigned W hGraph E X F/(ns i:ℝ) ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 (wpCompactSignedLimit M θ F)) := by
  simpa only [actualWpCompactSigned_eq_canonical] using
    wp_compact_signed_expectation_tendsto W hGraph E hE T AC MI S M N gs ns hn θ hθ hRate F

end WP.V5.Stage1.RegularizedHeat
