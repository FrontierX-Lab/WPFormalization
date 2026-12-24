import Papers.WP.Proof.Spectral.CriticalMatching.ActualCuspidalExclusion.SourceProbability
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCuspidalExclusion.CountUI
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.SourceTails

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualCuspidalExclusion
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

open WP.V5.Stage1.BudgetedCuspidalExclusion WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.EnergyIncrement WP.V5.Stage1.PantsEnergy


section Observable
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)

/-- The same literal cusp window on every stable type, including closed
finite prefixes; only the existing unstable convention is zero. -/
def sourceCuspWindow (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) : ENNReal:=
  if hs:WP.Stable g n then
    Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n hs X)
      (hGraph g n hs X) {e|e.val≤t} else 0

lemma sourceCuspWindow_measurable (R:SpectralClassicalRegularity W hGraph)
    (g n:ℕ)(t:ℝ)(ht:t<1/4) : Measurable (sourceCuspWindow W hGraph g n t):=by
  classical
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  by_cases hs:WP.Stable g n
  · let point:=fun X:G.Moduli g n (fun _=>0)=>packageMeasure _
      (Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n hs X)
        (hGraph g n hs X)) (R.cuspidalCounting g n hs X)
    have he:sourceCuspWindow W hGraph g n t=(fun X=>((point X).count ActualOperator.LowEnergy
        (ModelGap.lowPrefixWindow t ht):ENNReal)):=by
      funext X
      rw [sourceCuspWindow,dite_eq_left hs]
      exact WP.Probability.PointMeasure.count_spec ActualOperator.LowEnergy (point X) (ModelGap.lowPrefixWindow t ht)
    rw [he]
    exact (measurable_of_countable (fun N:ℕ=>(N:ENNReal))).comp
      ((pointMeasure_vague_count_measurable _).comp (R.cuspidalMeasurable g n hs))
  · have he:sourceCuspWindow W hGraph g n t=(fun _=>0):=by
      funext X
      exact dite_eq_right hs
    rw [he]
    exact measurable_const

lemma sourceCuspWindow_le_total (R:SpectralClassicalRegularity W hGraph)
    (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) :
    sourceCuspWindow W hGraph g n t X≤(sourcePositiveCountNat W hGraph R g n t ht X:ENNReal):=by
  by_cases hs:WP.Stable g n
  · rw [sourceCuspWindow,dite_eq_left hs]
    have hd:=CriticalMatching.cuspidalLowMeasure_le_total
      (sourceLift W g n hs X).group ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X)
    have he:=(sourcePositiveCountNat_cast W hGraph R g n t ht X).trans
      (sourcePositiveCount_of_stable W hGraph R g n hs t X)
    exact (hd {e|e.val≤t}).trans_eq he.symm
  · rw [sourceCuspWindow,dite_eq_right hs]
    exact zero_le

end Observable

/-- The original same-source positive-critical cuspidal prefix has zero
expected mass. Actual probability exclusion and actual total-count UI are
both supplied internally; no expected-exclusion field is used. -/
theorem source_actual_cuspidal_prefix_mean_tendsto_zero {P:WP.PsiTheory}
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
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0<t)(ht4:t<1/4)
 :
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
      sourceCuspWindow W hGraph g (n g) t X ∂wpProbability G g (n g)) atTop (𝓝 0):=by
  have hBad:=source_actual_cuspidal_window_failure_tendsto_zero G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI hE n c hc hn t ht0 ht4
  have hBad':Tendsto (fun g=>(wpProbability G g (n g))
      {X|sourceCuspWindow W hGraph g (n g) t X≠0}) atTop (𝓝 0):=by
    apply hBad.congr'
    apply Eventually.of_forall
    intro g
    apply congrArg (fun E:Set (G.Moduli g (n g) (fun _=>0))=>(wpProbability G g (n g)) E)
    ext X
    by_cases hs:WP.Stable g (n g)
    · simp only [sourceCuspWindow,dite_eq_left hs]
      exact ⟨fun h=>h.choose_spec,fun h=>⟨hs,h⟩⟩
    · simp [sourceCuspWindow,hs]
  apply dominated_count_lintegral_tendsto_zero (fun g=>wpProbability G g (n g))
    (fun g=>sourcePositiveCountNat W hGraph R g (n g) t ht4)
    (fun g=>sourceCuspWindow W hGraph g (n g) t)
    (fun g=>sourcePositiveCountNat_measurable W hGraph R g (n g) t ht4)
    (fun g=>sourceCuspWindow_measurable W hGraph R g (n g) t ht4)
    (fun g X=>sourceCuspWindow_le_total W hGraph R g (n g) t ht4 X) hBad'
  intro δ hδ
  obtain ⟨K,hK⟩:=ActualCompactMean.source_actual_prefix_count_tails G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI hE n c hc hn t ht0 ht4 δ hδ
  have hIN:∀ᶠg in atTop,Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>
      (sourcePositiveCountNat W hGraph R g (n g) t ht4 X:ℝ)) (wpProbability G g (n g)):=by
    filter_upwards [(source_actual_prefix_L1_matching G H A B W D hGraph R S RH b
      FS BG J PC F T AC Cuts MI hE n c hc hn t ht0 ht4).1] with g hg
    simpa only [sourcePositiveCountNat_real] using hg.1
  refine ⟨K,?_⟩
  filter_upwards [hK K le_rfl,hIN] with g hg hin
  let N:=sourcePositiveCountNat W hGraph R g (n g) t ht4
  have hi:Integrable (fun X:G.Moduli g (n g) (fun _=>0)=>if K<N X then (N X:ℝ) else 0)
      (wpProbability G g (n g)):=by
    apply (hin.indicator (s:={X|K<N X})
      (measurableSet_lt measurable_const (sourcePositiveCountNat_measurable W hGraph R g (n g) t ht4))).congr
    exact Eventually.of_forall (fun X=>by
      dsimp only
      by_cases hx:K<N X
      · rw [Set.indicator_of_mem (show X∈{Y|K<N Y} from hx),ite_eq_left hx]
      · rw [Set.indicator_of_notMem (show X∉{Y|K<N Y} from hx),ite_eq_right hx])
  have he:=ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun X=>by positivity))
  have he':ENNReal.ofReal (∫X:G.Moduli g (n g) (fun _=>0),
      if K<N X then (N X:ℝ) else 0 ∂wpProbability G g (n g))=
        ∫⁻X:G.Moduli g (n g) (fun _=>0),if K<N X then (N X:ENNReal) else 0 ∂wpProbability G g (n g):=by
    simpa only [apply_ite ENNReal.ofReal,ENNReal.ofReal_natCast,ENNReal.ofReal_zero] using he
  rw [←he']
  exact ENNReal.ofReal_le_ofReal hg

end WP.V5.Stage1.ActualCuspidalExclusion
