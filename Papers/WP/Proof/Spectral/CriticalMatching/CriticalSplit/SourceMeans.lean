import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.CompactStats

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

/-- The literal actual cuspidal full-multiplicity measure has zero compact-test
mean, with integrability at every finite stable type. -/
theorem source_actual_cuspidal_mean_vague {P:WP.PsiTheory}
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
    (_RG:MulticurveRestrictionGeometry G H T)(hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))

 :
    MeanVagueLimit ActualOperator.LowEnergy (fun g=>wpProbability G g (n g))
      (fun g=>actualCuspidalPoint W hGraph R g (n g)) (0:Measure ActualOperator.LowEnergy):=by
  intro f
  refine ⟨fun g=>cuspidal_compact_test_integrable W hGraph R g (n g) f,?_⟩
  obtain ⟨t,ht,hs⟩:=compact_test_positive_prefix f
  have he:=source_actual_cuspidal_prefix_mean_tendsto_zero G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI hE n c hc hn t ht.1 ht.2
  have hr:=(ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  have hb:=squeeze_zero_norm (fun g=>cusp_compact_expectation_norm_bound W hGraph R g (n g) f t ht.2 hs)
    (by simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero] using hr.const_mul ‖f.toBoundedContinuousFunction‖)
  simpa only [integral_zero_measure] using hb

/-- The SAME source spectral split now transfers the sharp total compact mean
onto the literal residual eigenspace measure. No trace/count identity is a new
premise. -/
theorem source_actual_residual_mean_vague {P:WP.PsiTheory}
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
      (fun g=>actualResidualPoint W hGraph R g (n g)) (energyIntensity c hE):=by
  have hTotal:=source_actual_mean_vague G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE n c hc hn
  have hCusp:=source_actual_cuspidal_mean_vague G H A B W D hGraph R S RH b FS BG J PC F T AC Cuts MI RG hE n c hc hn
  intro f
  refine ⟨fun g=>residual_compact_test_integrable W hGraph R g (n g) f,?_⟩
  have he:∀g,(∫X:G.Moduli g (n g) (fun _=>0),
      (∫e,f e ∂(actualResidualPoint W hGraph R g (n g) X).toMeasure) ∂wpProbability G g (n g))=
      (∫X:G.Moduli g (n g) (fun _=>0),
        (∫e,f e ∂(sourceActualPoint W hGraph R g (n g) X).toMeasure) ∂wpProbability G g (n g))-
      (∫X:G.Moduli g (n g) (fun _=>0),
        (∫e,f e ∂(actualCuspidalPoint W hGraph R g (n g) X).toMeasure) ∂wpProbability G g (n g)):=by
    intro g
    rw [←integral_sub ((hTotal f).1 g) ((hCusp f).1 g)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro X
    have h:=actual_source_compact_pairing_split W hGraph R g (n g) X f
    linarith
  simp_rw [he]
  simpa only [integral_zero_measure,sub_zero] using ((hTotal f).2.sub (hCusp f).2)

end WP.V5.Stage1.CriticalSplit
