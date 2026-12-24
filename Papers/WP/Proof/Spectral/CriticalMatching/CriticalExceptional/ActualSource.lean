import Papers.WP.Proof.Spectral.WeilPetersson.CriticalConclusionDefinitions
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalExceptional.ActualResidues
import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.Source
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SourceArbitrary
import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SourceArbitraryMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.CriticalExceptionalActual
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
/-- Join the already established laws and means on the literal WP
quotients, identifying their Poisson law by uniqueness. -/
private theorem assemble_actual_critical_spectrum {P:WP.PsiTheory}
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
    (hsplit : ∀ (gs ns : ℕ → ℕ) (c : ℝ), 0 < c → Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / Real.sqrt (gs i : ℝ)) atTop (𝓝 c) →
      ∃ hnu : IsFiniteMeasureOnCompacts (energyIntensity c hE),
        ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
          (let _ := hnu; IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
          LawConverges (fun i => wpProbability G (gs i) (ns i))
            (fun i X => (actualResidualPoint W hGraph R (gs i) (ns i) X,
              actualCuspidalPoint W hGraph R (gs i) (ns i) X)) Q (fun ξ => (ξ, zeroLowPoint)) ∧
          MeanVagueLimit ActualOperator.LowEnergy (fun i => wpProbability G (gs i) (ns i))
            (fun i => actualResidualPoint W hGraph R (gs i) (ns i)) (energyIntensity c hE) ∧
          MeanVagueLimit ActualOperator.LowEnergy (fun i => wpProbability G (gs i) (ns i))
            (fun i => actualCuspidalPoint W hGraph R (gs i) (ns i)) 0)
 :
    Measurable (waistToEnergy hE) ∧
    (∀c:ℝ,0<c→∃hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∀(gs ns:ℕ→ℕ)(hs:∀i,WP.Stable (gs i) (ns i)),
        CriticalRegime gs ns c→EventualActualNoncompact W gs ns hs→
        JoinedCriticalConclusion (literalSequence W hGraph gs ns hs)
          (sequenceTotalCertificates W hGraph R gs ns hs) (sequenceCuspData W hGraph gs ns hs)
          (sequenceSplitCertificates W hGraph R gs ns hs) c hE hnu) ∧
    UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
      R.uniformRegularity:=by
  refine ⟨(waistToEnergy_continuous hE).measurable,?_,?_⟩
  · intro c hc
    let hnu:=original_energyIntensity_finiteOnCompacts c hE
    let _:=hnu
    refine ⟨hnu,?_⟩
    intro gs ns hs hreg _hNC
    obtain ⟨hnum,Q,hQ,hAll,hPoint,hGap,hEnds,hVoid⟩:=source_arbitrary_genus_actual_point_and_gap_law
      G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE gs ns c hc hreg.1 hreg.2.2
    have hMean:=source_arbitrary_genus_actual_mean_vague G H A B W D hGraph R S RH b
      FS BG J PC F T AC Cuts MI RG hE gs ns c hc hreg.1 hreg.2.2
    obtain ⟨hnus,Qs,hQs,hJoint,hRMean,hCMean⟩ := hsplit gs ns c hc hreg.1 hreg.2.2
    let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
    have he:Qs=Q:=poissonPointProcessLaw_unique (energyIntensity c hE) Qs Q hQs hQ
    subst Qs
    have hpoint:sourcePoint B (literalSequence W hGraph gs ns hs)
        (sequenceTotalCertificates W hGraph R gs ns hs)=
        (fun i=>sourceActualPoint W hGraph R (gs i) (ns i)):=by
      funext i X
      exact (sourceActualPoint_of_stable W hGraph R (gs i) (ns i) (hs i) X).symm
    have hgap:(literalSequence W hGraph gs ns hs).gap=
        (fun i=>sourceActualGap W hGraph (gs i) (ns i)):=by
      funext i X
      unfold sourceActualGap
      rw [dite_eq_left (hs i)]
      rfl
    have hres:(fun i=>actualResidualPoint W hGraph R (gs i) (ns i))=
        residualSourcePoint B (literalSequence W hGraph gs ns hs)
          (sequenceCuspData W hGraph gs ns hs) (sequenceSplitCertificates W hGraph R gs ns hs):=by
      funext i X
      rw [actualResidualPoint,dite_eq_left (hs i)]
      rfl
    have hcusp:(fun i=>actualCuspidalPoint W hGraph R (gs i) (ns i))=
        cuspidalSourcePoint B (literalSequence W hGraph gs ns hs)
          (sequenceCuspData W hGraph gs ns hs) (sequenceSplitCertificates W hGraph R gs ns hs):=by
      funext i X
      rw [actualCuspidalPoint,dite_eq_left (hs i)]
      rfl
    rw [←hpoint] at hPoint hMean
    rw [←hgap] at hGap
    have hpair:(fun i X=>(actualResidualPoint W hGraph R (gs i) (ns i) X,
        actualCuspidalPoint W hGraph R (gs i) (ns i) X))=
        (fun i X=>(residualSourcePoint B (literalSequence W hGraph gs ns hs)
          (sequenceCuspData W hGraph gs ns hs) (sequenceSplitCertificates W hGraph R gs ns hs) i X,
          cuspidalSourcePoint B (literalSequence W hGraph gs ns hs)
            (sequenceCuspData W hGraph gs ns hs) (sequenceSplitCertificates W hGraph R gs ns hs) i X)):=by
      funext i X
      rw [congrFun (congrFun hres i) X,congrFun (congrFun hcusp i) X]
    rw [hpair] at hJoint
    rw [hres] at hRMean
    rw [hcusp] at hCMean
    exact ⟨Q,hAll,hPoint,hMean,firstGap_measurable,hGap,hEnds,hVoid,hJoint,hRMean,hCMean⟩
  · exact WP.V5.Stage1.UniformCuspidalExclusion.source_uniform_actual_cuspidal_exclusion
      G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI hE

/-- Complete actual critical terminal. The residual joint process and means
are obtained from the literal Eisenstein residue measure with all complex
multiplicities. The normal Eisenstein functions/identification contain no
statistical conclusion. Zero and the quarter endpoint remain excluded. -/
theorem source_actual_critical_exceptional_spectrum {P:WP.PsiTheory}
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
      R.uniformRegularity:= by
  apply assemble_actual_critical_spectrum G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE
  intro gs ns c hc hgs hn
  obtain ⟨hnus,Qs,hQs,_hAllResidue,Pi,hPiMeasure,_hPiMeas,hJoint,hRMean,hCMean⟩:=
    source_arbitrary_genus_actual_eisenstein_residual_process G H A B W D hGraph R S RH b
      FS BG J PC F T AC Cuts MI RG hE E hEi gs ns c hc hgs hn
  have hPi:Pi=actualResidualPoint W hGraph R:=by
    funext g n X
    have heq:(Pi g n X).toMeasure=(actualResidualPoint W hGraph R g n X).toMeasure:=by
      rw [hPiMeasure,source_actual_residual_point_eq_eisenstein_measure W hGraph R E hEi]
    exact pointMeasure_eq_of_toMeasure_eq heq
  subst Pi
  exact ⟨hnus, Qs, hQs, hJoint, hRMean, hCMean⟩

/-- The original joint laws on the closed spectral split. Both the total
measure and the residual and cuspidal measures are fixed by the same
actual operator and cusp atlas. -/
theorem source_actual_critical_orthogonal_spectrum {P:WP.PsiTheory}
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
 :
    Measurable (waistToEnergy hE) ∧
    (∀c:ℝ,0<c→∃hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∀(gs ns:ℕ→ℕ)(hs:∀i,WP.Stable (gs i) (ns i)),
        CriticalRegime gs ns c→EventualActualNoncompact W gs ns hs→
        JoinedCriticalConclusion (literalSequence W hGraph gs ns hs)
          (sequenceTotalCertificates W hGraph R gs ns hs) (sequenceCuspData W hGraph gs ns hs)
          (sequenceSplitCertificates W hGraph R gs ns hs) c hE hnu) ∧
    UniformCuspidalExclusionTarget B (literalFamily W hGraph) (literalCuspData W hGraph)
      R.uniformRegularity:= by
  apply assemble_actual_critical_spectrum G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE
  intro gs ns c hc hgs hn
  exact source_arbitrary_genus_actual_split G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG
    hE gs ns c hc hgs hn

end WP.V5.Stage1.CriticalExceptionalActual
