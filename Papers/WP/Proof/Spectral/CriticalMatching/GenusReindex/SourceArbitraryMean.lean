import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequentialUniformity
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.SourceMean
import Papers.WP.Proof.Probability.PoissonLawUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.GenusReindex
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

open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.ActualSourceNoncompact

open WP.V5.Stage1.ActualPointProcessMatching

/-- The unchanged all-index compact-test mean target along arbitrary
critical genus sequences. Integrability at every fixed stable type is
retained, and the limit is obtained by the proved diagonal-extension theorem. -/
theorem source_arbitrary_genus_actual_mean_vague {P:WP.PsiTheory}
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
    (RG:MulticurveRestrictionGeometry G H T)(hE:ModelEnergyRange)(gs ns:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hgs:Tendsto gs atTop atTop)
    (hn:Tendsto (fun i=>(ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c))
 :
    MeanVagueLimit ActualOperator.LowEnergy (fun i=>wpProbability G (gs i) (ns i))
      (fun i=>sourceActualPoint W hGraph R (gs i) (ns i)) (energyIntensity c hE):=by
  intro f
  refine ⟨fun i=>ActualCompactMean.actual_point_compact_test_integrable
    W hGraph R (gs i) (ns i) f,?_⟩
  apply critical_genus_reindex c hc.le
    (fun g n=>∫X:G.Moduli g n (fun _=>0),
      (∫e,f e ∂(sourceActualPoint W hGraph R g n X).toMeasure) ∂wpProbability G g n)
    (∫e,f e ∂energyIntensity c hE) ?_ gs ns hgs hn
  intro m hm
  exact (ActualCompactMean.source_actual_mean_vague G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI RG hE m c hc hm f).2

end WP.V5.Stage1.GenusReindex
