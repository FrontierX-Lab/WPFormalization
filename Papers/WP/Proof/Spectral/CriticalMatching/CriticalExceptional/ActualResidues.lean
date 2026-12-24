import Papers.WP.Proof.Spectral.Cusps.EisensteinResidualIdentification
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplitReindex.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualEisensteinResidualSource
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
open WP.V5.Stage1.ActualEisensteinResidual WP.V5.Stage1.RegularizedHeat.SourceProposal

section SourceObjects
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)

/-- Only the actual cusp-indexed Eisenstein functions on the literal source
quotient. No statistical or spectral-identification field occurs. -/
abbrev SourceEisensteinFamily:=∀(g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0)),
  Fin ((literalCuspData W hGraph).atlas g n hs X).count→ℂ→
    ActualPDE.Surface (sourceLift W g n hs X).group→ℂ

def SourceEisensteinIdentification (E:SourceEisensteinFamily W hGraph):Prop:=
  ∀g n hs X,EisensteinIdentification (sourceLift W g n hs X).group
    ((literalCuspData W hGraph).atlas g n hs X) (E g n hs X)

/-- Pure literal positive residue measure; no classical proof is used to
construct a counting certificate in this DATA value. -/
def sourceEisensteinResidueMeasure (E:SourceEisensteinFamily W hGraph)
    (g n:ℕ)(X:G.Moduli g n (fun _=>0)):Measure ActualOperator.LowEnergy:=
  if hs:WP.Stable g n then actualEisensteinResidueLowMeasure (sourceLift W g n hs X).group
    ((literalCuspData W hGraph).atlas g n hs X) (E g n hs X) else 0

/-- Full actual positive residue measure equality on every type. The
independent ordinary residue completeness is consumed, not assumed as a
new source field. Stable closed finite prefixes and the zero deletion remain. -/
lemma source_actual_residual_point_eq_eisenstein_measure
    (R:SpectralClassicalRegularity W hGraph)(E:SourceEisensteinFamily W hGraph)
    (hE:SourceEisensteinIdentification W hGraph E)
    (g n:ℕ)(X:G.Moduli g n (fun _=>0)) :
    (actualResidualPoint W hGraph R g n X).toMeasure=sourceEisensteinResidueMeasure W hGraph E g n X:=by
  by_cases hs:WP.Stable g n
  · rw [actualResidualPoint,sourceEisensteinResidueMeasure,dite_eq_left hs,dite_eq_left hs]
    exact residualLowMeasure_eq_actual_eisenstein_residue_measure
      (sourceLift W g n hs X).group ((literalCuspData W hGraph).atlas g n hs X)
      (hGraph g n hs X) (E g n hs X) (hE g n hs X) (measure_ne_top _ _)
      (R.splitIdentification g n hs X).1 (R.splitIdentification g n hs X).2.1
  · simp only [actualResidualPoint,sourceEisensteinResidueMeasure,dite_eq_right hs,zeroLowPoint]
end SourceObjects

/-- The actual Eisenstein-residue point process, its full complex
multiplicities, Borel packaging, joint cusp limit and ALL-index mean limits.
The genuine point witness has the literal residue measure at every source X;
no conditional computed definition is claimed TYPE/VALUE-clean. -/
theorem source_arbitrary_genus_actual_eisenstein_residual_process {P:WP.PsiTheory}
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
    (gs ns:ℕ→ℕ)(c:ℝ)(hc:0<c)(hgs:Tendsto gs atTop atTop)
    (hn:Tendsto (fun i=>(ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c))
 :
    ∃ hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _:=hnu;IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
        ∃Pi:∀g n,G.Moduli g n (fun _=>0)→PointMeasure ActualOperator.LowEnergy,
          (∀g n X,(Pi g n X).toMeasure=sourceEisensteinResidueMeasure W hGraph E g n X) ∧
          (∀g n,Measurable (Pi g n)) ∧
          LawConverges (fun i=>wpProbability G (gs i) (ns i))
            (fun i X=>(Pi (gs i) (ns i) X,actualCuspidalPoint W hGraph R (gs i) (ns i) X))
            Q (fun ξ=>(ξ,zeroLowPoint)) ∧
          MeanVagueLimit ActualOperator.LowEnergy (fun i=>wpProbability G (gs i) (ns i))
            (fun i=>Pi (gs i) (ns i)) (energyIntensity c hE) ∧
          MeanVagueLimit ActualOperator.LowEnergy (fun i=>wpProbability G (gs i) (ns i))
            (fun i=>actualCuspidalPoint W hGraph R (gs i) (ns i)) 0:=by
  obtain ⟨hnu,Q,hQ,hJ,hRMean,hCMean⟩:=source_arbitrary_genus_actual_split G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI RG hE gs ns c hc hgs hn
  let _:=hnu
  refine ⟨hnu,Q,hQ,EnergyFinitePPP.lowEnergy_poisson_allFinite _ Q hQ,
    actualResidualPoint W hGraph R,?_,?_,hJ,hRMean,hCMean⟩
  · exact source_actual_residual_point_eq_eisenstein_measure W hGraph R E hEi
  · exact actualResidualPoint_measurable W hGraph R

end WP.V5.Stage1.ActualEisensteinResidualSource
