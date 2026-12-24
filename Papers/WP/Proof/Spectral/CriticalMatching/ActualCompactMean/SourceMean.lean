import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.SourceTails
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.CompactPoissonMean
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.CompactWindow
import Papers.WP.Proof.Spectral.CriticalMatching.FixedTypeIntegrability.SourcePrefix
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceProcess

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualCompactMean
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

/-- EVERY fixed type uses its original actual point observable. Only the
existing unstable convention is empty; stable finite prefixes are retained. -/
lemma actual_point_compact_test_integrable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)
    (R:SpectralClassicalRegularity W hGraph)(g n:ℕ)(f:C_c(ActualOperator.LowEnergy,ℝ)) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      ∫e,f e ∂(sourceActualPoint W hGraph R g n X).toMeasure) (wpProbability G g n):=by
  classical
  by_cases hs:WP.Stable g n
  · have he:(fun X:G.Moduli g n (fun _=>0)=>
      ∫e,f e ∂(sourceActualPoint W hGraph R g n X).toMeasure)=
      (fun X=>∫e,f e ∂(actualLowPoint (literalFamily W hGraph g n hs)
        (R.lowCounting g n hs) X).toMeasure):=by
      funext X
      rw [sourceActualPoint_of_stable W hGraph R g n hs]
    rw [he]
    exact stable_actual_compact_test_integrable W hGraph R g n hs f
  · have he:(fun X:G.Moduli g n (fun _=>0)=>
      ∫e,f e ∂(sourceActualPoint W hGraph R g n X).toMeasure)=(fun _=>0):=by
      funext X
      simp only [sourceActualPoint,dite_eq_right hs,WP.Probability.emptyPointMeasure,integral_zero_measure]
    rw [he]
    exact integrable_zero _ _ _

/-- The existing full compact-test mean target, including integrability at
EVERY finite stable genus. The actual measure has not been modified on a
stable finite prefix. -/
theorem source_actual_mean_vague {P:WP.PsiTheory}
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
    MeanVagueLimit ActualOperator.LowEnergy (fun g=>wpProbability G g (n g))
      (fun g=>sourceActualPoint W hGraph R g (n g)) (energyIntensity c hE):=by
  obtain ⟨hnu,Q,hQ,_hAll,hLaw⟩:=source_actual_exceptional_point_process G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE n c hc hn
  let _:=hnu
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  intro f
  have hI:∀g,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      ∫e,f e ∂(sourceActualPoint W hGraph R g (n g) X).toMeasure) (wpProbability G g (n g)):=
    fun g=>actual_point_compact_test_integrable W hGraph R g (n g) f
  refine ⟨hI,?_⟩
  have hQmean:=poisson_compact_test_mean (energyIntensity c hE) Q hQ f
  obtain ⟨t,ht,hSupport⟩:=compact_test_positive_prefix f
  let C:ℝ:=‖f.toBoundedContinuousFunction‖
  have hC:0≤C:=norm_nonneg _
  have hbound:∀g (X:G.Moduli g (n g) (fun _=>0)),
      |∫e,f e ∂(sourceActualPoint W hGraph R g (n g) X).toMeasure|≤
        C*(sourcePositiveCountNat W hGraph R g (n g) t ht.2 X:ℝ):=by
    intro g X
    have h:=pointMeasure_integral_norm_le_count
      f.toBoundedContinuousFunction.norm_coe_le_norm (ModelGap.lowPrefixWindow t ht.2)
      hSupport (sourceActualPoint W hGraph R g (n g) X)
    simpa only [Real.norm_eq_abs,sourceActualPoint_prefix,CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,C] using h
  have hIN:∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCountNat W hGraph R g (n g) t ht.2 X:ℝ)) (wpProbability G g (n g)):=by
    apply Eventually.of_forall
    intro g
    simpa only [sourcePositiveCountNat_real] using
      source_positive_count_integrable W hGraph R g (n g) t
  have hTail:=scalar_tail_of_nat_count_tail (fun g=>wpProbability G g (n g))
    (fun g X=>∫e,f e ∂(sourceActualPoint W hGraph R g (n g) X).toMeasure)
    (fun g=>sourcePositiveCountNat W hGraph R g (n g) t ht.2)
    (fun g=>sourcePositiveCountNat_measurable W hGraph R g (n g) t ht.2)
    hIN C hC hbound
    (source_actual_prefix_count_tails G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI hE n c hc hn t ht.1 ht.2)
  have hMean:=mean_tendsto_of_law_and_L1_tails
    (fun g=>wpProbability G g (n g)) (fun g=>sourceActualPoint W hGraph R g (n g))
    (Q:Measure (PointMeasure ActualOperator.LowEnergy)) id
    (fun ξ:PointMeasure ActualOperator.LowEnergy=>∫e,f e ∂ξ.toMeasure)
    (compact_pairing_continuous f)
    (WP.Spectral.wpProbability_eventually_probability P G n
      ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1))
    (fun g=>sourceActualPoint_measurable W hGraph R g (n g)) aemeasurable_id
    (Eventually.of_forall hI) (by simpa only [id_eq] using hQmean.1) hLaw hTail
  simpa only [id_eq,hQmean.2] using hMean

end WP.V5.Stage1.ActualCompactMean
