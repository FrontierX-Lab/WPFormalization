import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequentialUniformity
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap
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

/-- The full arbitrary-genus version, not an id-genus substitution. A genuine
strict failure subsequence is extended to a critical integer n(g), and PPP
uniqueness fixes ONE target law for every bounded continuous test. -/
theorem source_arbitrary_genus_actual_point_and_gap_law {P:WP.PsiTheory}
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
        IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
        LawConverges (fun i=>wpProbability G (gs i) (ns i))
          (fun i=>sourceActualPoint W hGraph R (gs i) (ns i)) Q id ∧
        LawConverges (fun i=>wpProbability G (gs i) (ns i))
          (fun i=>sourceActualGap W hGraph (gs i) (ns i)) Q firstGap ∧
        (Q:Measure (PointMeasure ActualOperator.LowEnergy))
          {ξ|0<firstGap ξ ∧ firstGap ξ<1/4}=1 ∧
        ∀ t : ℝ, 0 ≤ t → t < 1/4 →
          (Q:Measure (PointMeasure ActualOperator.LowEnergy)) {ξ|t<firstGap ξ}=
            ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
              {e:ActualOperator.LowEnergy|e.val≤t}).toReal)):=by
  let base:ℕ→ℕ:=fun g=>⌊c*Real.sqrt (g:ℝ)⌋₊
  have hb:Tendsto (fun g:ℕ=>(base g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c):=
    floor_sqrt_critical_ratio c hc.le
  obtain ⟨hnu,Q,hQ,hAll,_hP,_hG,hEnds,_hPhysical⟩:=source_actual_exceptional_point_and_gap_law
    G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE base c hc hb
  let _:=hnu
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  refine ⟨hnu,Q,hQ,hAll,?_,?_,hEnds,?_⟩
  · intro f
    apply critical_genus_reindex c hc.le
      (fun g n=>∫X:G.Moduli g n (fun _=>0),f (sourceActualPoint W hGraph R g n X) ∂wpProbability G g n)
      (∫ξ:PointMeasure ActualOperator.LowEnergy,f (id ξ) ∂Q) ?_ gs ns hgs hn
    intro m hm
    obtain ⟨hnum,Qm,hQm,_hAllm,hPm,_hGm,_hEndsm,_hPhysicalm⟩:=source_actual_exceptional_point_and_gap_law
      G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE m c hc hm
    have he:Qm=Q:=poissonPointProcessLaw_unique (energyIntensity c hE) Qm Q hQm hQ
    subst Qm
    exact hPm f
  · intro f
    apply critical_genus_reindex c hc.le
      (fun g n=>∫X:G.Moduli g n (fun _=>0),f (sourceActualGap W hGraph g n X) ∂wpProbability G g n)
      (∫ξ:PointMeasure ActualOperator.LowEnergy,f (firstGap ξ) ∂Q) ?_ gs ns hgs hn
    intro m hm
    obtain ⟨hnum,Qm,hQm,_hAllm,_hPm,hGm,_hEndsm,_hPhysicalm⟩:=source_actual_exceptional_point_and_gap_law
      G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE m c hc hm
    have he:Qm=Q:=poissonPointProcessLaw_unique (energyIntensity c hE) Qm Q hQm hQ
    subst Qm
    exact hGm f
  · intro t _ht0 ht
    exact ModelGap.original_model_gap_void c hE Q hQ t ht

end WP.V5.Stage1.GenusReindex
