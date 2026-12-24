import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.SourceMeans
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.SourceLaws
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequentialUniformity
import Papers.WP.Proof.Probability.PoissonLawUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.CriticalSplitReindex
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

open WP.V5.Stage1.CriticalSplit WP.V5.Stage1.GenusReindex
/-- Genuine arbitrary-genus reindexing of the actual joint spectral split and
both all-index compact means. ONE PPP law is fixed by proved uniqueness. -/
theorem source_arbitrary_genus_actual_split {P:WP.PsiTheory}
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
    ∃ hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _:=hnu;IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        LawConverges (fun i=>wpProbability G (gs i) (ns i))
          (fun i X=>(actualResidualPoint W hGraph R (gs i) (ns i) X,
            actualCuspidalPoint W hGraph R (gs i) (ns i) X)) Q (fun ξ=>(ξ,zeroLowPoint)) ∧
        MeanVagueLimit ActualOperator.LowEnergy (fun i=>wpProbability G (gs i) (ns i))
          (fun i=>actualResidualPoint W hGraph R (gs i) (ns i)) (energyIntensity c hE) ∧
        MeanVagueLimit ActualOperator.LowEnergy (fun i=>wpProbability G (gs i) (ns i))
          (fun i=>actualCuspidalPoint W hGraph R (gs i) (ns i)) 0:=by
  let base:ℕ→ℕ:=fun g=>⌊c*Real.sqrt (g:ℝ)⌋₊
  have hb:Tendsto (fun g:ℕ=>(base g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c):=
    floor_sqrt_critical_ratio c hc.le
  obtain ⟨hnu,Q,hQ,_hR,_hC,_hJoint⟩:=source_actual_residual_cuspidal_joint_law
    G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE base c hc hb
  let _:=hnu
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  refine ⟨hnu,Q,hQ,?_,?_,?_⟩
  · intro f
    apply critical_genus_reindex c hc.le
      (fun g n=>∫X:G.Moduli g n (fun _=>0),
        f (actualResidualPoint W hGraph R g n X,actualCuspidalPoint W hGraph R g n X) ∂wpProbability G g n)
      (∫ξ:PointMeasure ActualOperator.LowEnergy,f (ξ,zeroLowPoint) ∂Q) ?_ gs ns hgs hn
    intro m hm
    obtain ⟨hnum,Qm,hQm,_hr,_hc,hJ⟩:=source_actual_residual_cuspidal_joint_law
      G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE m c hc hm
    have he:Qm=Q:=poissonPointProcessLaw_unique (energyIntensity c hE) Qm Q hQm hQ
    subst Qm
    exact hJ f
  · intro f
    refine ⟨fun i=>residual_compact_test_integrable W hGraph R (gs i) (ns i) f,?_⟩
    apply critical_genus_reindex c hc.le
      (fun g n=>∫X:G.Moduli g n (fun _=>0),
        (∫e,f e ∂(actualResidualPoint W hGraph R g n X).toMeasure) ∂wpProbability G g n)
      (∫e,f e ∂energyIntensity c hE) ?_ gs ns hgs hn
    intro m hm
    exact (source_actual_residual_mean_vague G H A B W D hGraph R S RH b
      FS BG J PC F T AC Cuts MI RG hE m c hc hm f).2
  · intro f
    refine ⟨fun i=>cuspidal_compact_test_integrable W hGraph R (gs i) (ns i) f,?_⟩
    apply critical_genus_reindex c hc.le
      (fun g n=>∫X:G.Moduli g n (fun _=>0),
        (∫e,f e ∂(actualCuspidalPoint W hGraph R g n X).toMeasure) ∂wpProbability G g n)
      (∫e,f e ∂(0:Measure ActualOperator.LowEnergy)) ?_ gs ns hgs hn
    intro m hm
    exact (source_actual_cuspidal_mean_vague G H A B W D hGraph R S RH b
      FS BG J PC F T AC Cuts MI RG hE m c hc hm f).2

end WP.V5.Stage1.CriticalSplitReindex
