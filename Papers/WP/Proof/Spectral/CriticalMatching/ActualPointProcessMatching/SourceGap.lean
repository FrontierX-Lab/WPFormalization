import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceProcess
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Spectral.ModelSpectrum.FirstGapContinuity
import Papers.WP.Proof.Critical.ModelEnergyGap.Distribution

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualPointProcessMatching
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

section GapObservable
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
  {hc:CompleteAmbient A}{B:SourceBundle A hc}(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)

/-- The actual uncapped spectral gap. Only the finite unstable genus prefix
uses the irrelevant quarter convention; a closed stable surface is not capped. -/
def sourceActualGap (g n:ℕ)(X:G.Moduli g n (fun _=>0)) : ℝ :=
  if hs:WP.Stable g n then actualGapVariable (literalFamily W hGraph g n hs) X else 1/4

lemma sourceActualPoint_firstGap_eventually (R:SpectralClassicalRegularity W hGraph)
    (n:ℕ→ℕ)(c:ℝ)(hc0:0<c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    ∀ᶠg in atTop,∀X:G.Moduli g (n g) (fun _=>0),
      firstGap (sourceActualPoint W hGraph R g (n g) X)=sourceActualGap W hGraph g (n g) X := by
  filter_upwards [critical_actual_source_eventually_noncompact W n c hc0 hn,
    eventually_ge_atTop 2] with g hnc hg
  have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
  intro X
  rw [sourceActualPoint_of_stable W hGraph R g (n g) hs]
  unfold sourceActualGap
  rw [dite_eq_left hs]
  exact firstGap_actual_measure (sourceLift W g (n g) hs X).group (hGraph g (n g) hs X)
    (R.lowCounting g (n g) hs X) (hnc hs X)
end GapObservable

/-- Positive-density actual spectral PPP and uncapped actual gap law, with
its physical-waist survival formula. Noncompactness is proved from the SAME
actual source cusp atlas; no closed-surface cap is inserted. -/
theorem source_actual_exceptional_point_and_gap_law {P:WP.PsiTheory}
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
    (RG:MulticurveRestrictionGeometry G H T)(hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
 :
    ∃ hnu:IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
        (let _:=hnu;IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q) ∧
        IsPoissonPointProcessLawAllFinite ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
        LawConverges (fun g=>wpProbability G g (n g))
          (fun g=>sourceActualPoint W hGraph R g (n g)) Q id ∧
        LawConverges (fun g=>wpProbability G g (n g))
          (fun g=>sourceActualGap W hGraph g (n g)) Q firstGap ∧
        (Q:Measure (PointMeasure ActualOperator.LowEnergy))
          {ξ|0<firstGap ξ ∧ firstGap ξ<1/4}=1 ∧
        ∀ s : ℝ, 0 ≤ s →
          (Q:Measure (PointMeasure ActualOperator.LowEnergy)) {ξ|modelEnergy s<firstGap ξ}=
            ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (s/2)-1)))) := by
  obtain ⟨hnu,Q,hQ,hAll,hLaw⟩:=source_actual_exceptional_point_process G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE n c hc hn
  let _:=hnu
  refine ⟨hnu,Q,hQ,hAll,hLaw,?_,ModelGap.original_model_gap_between_endpoints c hE Q hQ hc,?_⟩
  · have hgap:=lawConverges_continuous_map (fun g=>wpProbability G g (n g))
      (fun g=>sourceActualPoint W hGraph R g (n g)) (Q:Measure _) id hLaw firstGap firstGap_continuous
    intro f
    apply (hgap f).congr'
    filter_upwards [sourceActualPoint_firstGap_eventually W hGraph R n c hc hn] with g hg
    apply integral_congr_ae
    exact Eventually.of_forall (fun X=>congrArg f (hg X))
  · intro s hs
    exact ModelGap.original_model_gap_physical_formula c hE Q hQ s hs

end WP.V5.Stage1.ActualPointProcessMatching
