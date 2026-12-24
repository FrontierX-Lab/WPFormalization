import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.PrefixTransfer
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.ConstantProbability
import Papers.WP.Proof.Probability.PointMeasureTopology
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.CriticalSplit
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

/-- ONE genuine model PPP controls the literal residual process and the
joint residual/cuspidal pair of the SAME actual operator. The actual cusp
probability exclusion is proved internally, rather than being a new field. -/
theorem source_actual_residual_cuspidal_joint_law {P:WP.PsiTheory}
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
        LawConverges (fun g=>wpProbability G g (n g))
          (fun g=>actualResidualPoint W hGraph R g (n g)) Q id ∧
        LawConverges (fun g=>wpProbability G g (n g))
          (fun g=>actualCuspidalPoint W hGraph R g (n g)) (Measure.dirac zeroLowPoint) id ∧
        LawConverges (fun g=>wpProbability G g (n g))
          (fun g X=>(actualResidualPoint W hGraph R g (n g) X,
            actualCuspidalPoint W hGraph R g (n g) X)) Q (fun ξ=>(ξ,zeroLowPoint)):=by
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  let :TopologicalSpace.MetrizableSpace (PointMeasure ActualOperator.LowEnergy):=
    (pointMeasure_vague_metrizable_secondCountable ActualOperator.LowEnergy).1
  let :SecondCountableTopology (PointMeasure ActualOperator.LowEnergy):=
    (pointMeasure_vague_metrizable_secondCountable ActualOperator.LowEnergy).2
  let :MetricSpace (PointMeasure ActualOperator.LowEnergy):=
    TopologicalSpace.metrizableSpaceMetric (PointMeasure ActualOperator.LowEnergy)
  have hp:=WP.Spectral.wpProbability_eventually_probability P G n
    ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1)
  have hbad:∀t:ℝ,0<t→t<1/4→Tendsto (fun g=>(wpProbability G g (n g))
      {X|sourceCuspWindow W hGraph g (n g) t X≠0}) atTop (𝓝 0):=by
    intro t ht0 ht4
    have h:=source_actual_cuspidal_window_failure_tendsto_zero G H A B W D hGraph R S RH b
      FS BG J PC F T AC Cuts MI hE n c hc hn t ht0 ht4
    apply h.congr'
    apply Eventually.of_forall
    intro g
    apply congrArg (fun E:Set (G.Moduli g (n g) (fun _=>0))=>(wpProbability G g (n g)) E)
    ext X
    by_cases hs:WP.Stable g (n g)
    · simp only [sourceCuspWindow,dite_eq_left hs]
      exact ⟨fun h=>h.choose_spec,fun h=>⟨hs,h⟩⟩
    · simp [sourceCuspWindow,hs]
  obtain ⟨hnu,Q,hQ,hcounts⟩:=source_actual_joint_prefix_count_laws G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI RG hE n c hc hn
  have hr:=residual_point_law_of_actual_prefix_laws W hGraph R n hp hbad Q hcounts
  have hcusp:=cuspidal_point_law_zero_of_actual_prefix_exclusion W hGraph R n hp hbad
  refine ⟨hnu,Q,hQ,hr,hcusp,?_⟩
  exact lawConverges_prodMk_const_eventually
    (fun g=>wpProbability G g (n g))
    (fun g=>actualResidualPoint W hGraph R g (n g))
    (fun g=>actualCuspidalPoint W hGraph R g (n g)) (Q:Measure _) id zeroLowPoint hp
    (Eventually.of_forall (fun g=>(actualResidualPoint_measurable W hGraph R g (n g)).aemeasurable))
    (Eventually.of_forall (fun g=>(actualCuspidalPoint_measurable W hGraph R g (n g)).aemeasurable))
    aemeasurable_id hr
    (law_to_dirac_distance_probability (fun g=>wpProbability G g (n g))
      (fun g=>actualCuspidalPoint W hGraph R g (n g)) zeroLowPoint hp
      (fun g=>actualCuspidalPoint_measurable W hGraph R g (n g)) hcusp)

end WP.V5.Stage1.CriticalSplit
