import Papers.WP.Proof.Spectral.CriticalMatching.CriticalExceptional.ActualSource
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


open WP.V5.Stage1.SharpCountMatching WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

open WP.Critical WP.Probability WP.V5.Stage1.ActualEtaMatching WP.V5.Stage1.GoodPantsLowerCount

open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.FixedTypeIntegrability
open WP.Probability.PoissonIntegral
open scoped CompactlySupported


open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.ActualCompactMean

open WP.V5.Stage1.CriticalSplit WP.V5.Stage1.CriticalSplitReindex WP.V5.Stage1.GenusReindex
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.PantsEnergy
open WP.V5.Stage1.ActualEisensteinResidualSource

/-- Faithful normal-source replacement of the retired thin initializer.
The actual Eisenstein-residue full-multiplicity process supplies the joint
residual/cuspidal law and means; no desired representation field is added. -/
theorem criticalExceptionalSpectrum {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (RG:MulticurveRestrictionGeometry G H T)(hE:ModelEnergyRange)
    (E:SourceEisensteinFamily W hGraph)(hEi:SourceEisensteinIdentification W hGraph E)
 :
    Measurable (waistToEnergy hE) ∧
    (∀c:ℝ,0<c→∃hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∀(gs ns:ℕ→ℕ)(hs:∀i,WP.Stable (gs i) (ns i)),
        CriticalRegime gs ns c→EventualActualNoncompact W gs ns hs→
        JoinedCriticalConclusion (literalSequence W hGraph gs ns hs)
          (sequenceTotalCertificates W hGraph R gs ns hs) (sequenceCuspData W hGraph gs ns hs)
          (sequenceSplitCertificates W hGraph R gs ns hs) c hE hnu) ∧
    UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
      R.uniformRegularity :=by
  exact WP.V5.Stage1.CriticalExceptionalActual.source_actual_critical_exceptional_spectrum
    G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE E hEi

end WP.V5.Task2.CriticalMoving.Wrappers
