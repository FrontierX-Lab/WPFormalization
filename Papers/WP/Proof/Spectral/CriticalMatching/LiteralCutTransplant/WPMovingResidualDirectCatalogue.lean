import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackActual
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualOriginalCatalogue

/-! The residual and cuspidal laws of Corollary 16.2 for the original WP catalogue
with the eigenfunction comparison supplied by the proved universal-cover estimate. -/

noncomputable section
set_option autoImplicit false

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.RandomGeometry WP.Probability
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.CutNeighborhood
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.ActualCuspidalExclusion
open WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Critical.DisjointPants WP.V5.Stage1.EnergyIncrement
open WP.V5.Stage1.ActualPointProcessMatching
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

/-- The original joint law, tail expectations, initial windows and rescaled cuspidal gap. -/
theorem wp_moving_residual_exhaustion_of_original_catalogue_direct
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u, v, w, uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hRatio : Tendsto (fun g => Real.log (1 / cuspScale g (n g)) /
      (cuspScale g (n g) * Real.log g)) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => (movingSourceResidualDeficitPoint hG Q g (n g) X,
        movingSourceCuspidalDeficitPoint hG Q g (n g) X))
          movingEdgePoissonLaw (fun ξ => (ξ, emptyPointMeasure)) ∧
    (∀ a > 0,
      Tendsto (fun g => ∫⁻ X, (movingSourceResidualDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a ≤ x.val} ∂wpProbability G g (n g)) atTop
        (𝓝 (ENNReal.ofReal (edgeIntensityConstant / a))) ∧
      Tendsto (fun g => ∫⁻ X, (movingSourceCuspidalDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a ≤ x.val} ∂wpProbability G g (n g)) atTop (𝓝 0)) ∧
    (∀ j : ℕ, Tendsto (fun g => wpProbability G g (n g) {X | ¬ ∃ a > 0,
      j ≤ movingSourcePrefixCount hG Q g (n g) a X ∧
      sourceCuspWindow W hG g (n g) (1 / 4 - a * (cuspScale g (n g)) ^ 2) X = 0}) atTop (𝓝 0)) ∧
    ∀ ε > 0, Tendsto (fun g => wpProbability G g (n g)
      {X | ε ≤ |(1 / 4 - movingSourceCuspidalGap hG Q g (n g) X) /
        (cuspScale g (n g)) ^ 2|}) atTop (𝓝 0) := by
  exact wp_moving_residual_exhaustion_of_original_catalogue A B W D T AC Cuts RG MI FF hs03
    positive_hyperbolic_eigenfunction_harnack hG Q S R b FS BG J PC n hc hp hRatio

end WP.V5.Stage1.LiteralCutTransplant
