import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.Points
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.SourceMean
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCuspidalExclusion.ExpectedWindow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Stage1.CriticalSplit
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.CriticalMatching
open WP.V5.Stage1.SharpCountMatching WP.V5.Stage1.FixedTypeIntegrability
open WP.V5.Stage1.ActualSpectralDeficit
open WP.V5.Stage1.ActualCompactMean WP.Probability WP.Probability.PoissonIntegral
open scoped ENNReal _root_.Topology CompactlySupported

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)
    (R:SpectralClassicalRegularity W hGraph)

/-- Fixed-type integrability applies to the actual submeasures, retaining every
stable closed finite prefix rather than changing the observable there. -/
lemma compact_pairing_integrable_of_total_domination (g n:ℕ)
    (Ξ:G.Moduli g n (fun _=>0)→PointMeasure ActualOperator.LowEnergy)
    (hΞ:Measurable Ξ)
    (hle:∀X,(Ξ X).toMeasure≤(sourceActualPoint W hGraph R g n X).toMeasure)
    (f:C_c(ActualOperator.LowEnergy,ℝ)) :
    Integrable (fun X=>∫e,f e ∂(Ξ X).toMeasure) (wpProbability G g n):=by
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  obtain ⟨t,ht,hs⟩:=compact_test_positive_prefix f
  have hm:Measurable (fun X=>∫e,f e ∂(Ξ X).toMeasure):=
    (pointMeasure_integral_measurable f.continuous.measurable).comp hΞ
  have hI:Integrable (fun X:G.Moduli g n (fun _=>0)=>
      ‖f.toBoundedContinuousFunction‖*(sourcePositiveCountNat W hGraph R g n t ht.2 X:ℝ))
      (wpProbability G g n):=by
    apply Integrable.const_mul
    simpa only [sourcePositiveCountNat_real] using source_positive_count_integrable W hGraph R g n t
  apply hI.mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro X
  have hcount:(Ξ X).count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht.2)≤
      sourcePositiveCountNat W hGraph R g n t ht.2 X:=by
    have he:((Ξ X).count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht.2):ENNReal)≤
        (sourcePositiveCountNat W hGraph R g n t ht.2 X:ENNReal):=by
      rw [←PointMeasure.count_spec,←sourceActualPoint_prefix W hGraph R g n t ht.2 X,
        ←PointMeasure.count_spec]
      exact hle X _
    exact_mod_cast he
  exact (pointMeasure_integral_norm_le_count f.toBoundedContinuousFunction.norm_coe_le_norm
    (ModelGap.lowPrefixWindow t ht.2) hs (Ξ X)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (norm_nonneg _))

lemma residual_compact_test_integrable (g n:ℕ)(f:C_c(ActualOperator.LowEnergy,ℝ)) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      ∫e,f e ∂(actualResidualPoint W hGraph R g n X).toMeasure) (wpProbability G g n):=
  compact_pairing_integrable_of_total_domination W hGraph R g n _
    (actualResidualPoint_measurable W hGraph R g n)
    (actualResidualPoint_le_total W hGraph R g n) f

lemma cuspidal_compact_test_integrable (g n:ℕ)(f:C_c(ActualOperator.LowEnergy,ℝ)) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      ∫e,f e ∂(actualCuspidalPoint W hGraph R g n X).toMeasure) (wpProbability G g n):=
  compact_pairing_integrable_of_total_domination W hGraph R g n _
    (actualCuspidalPoint_measurable W hGraph R g n)
    (actualCuspidalPoint_le_total W hGraph R g n) f

lemma actual_source_compact_pairing_split (g n:ℕ)(X:G.Moduli g n (fun _=>0))
    (f:C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫e,f e ∂(sourceActualPoint W hGraph R g n X).toMeasure)=
      (∫e,f e ∂(actualResidualPoint W hGraph R g n X).toMeasure)+
      (∫e,f e ∂(actualCuspidalPoint W hGraph R g n X).toMeasure):=by
  rw [actual_source_measure_split W hGraph R g n X]
  exact integral_add_measure f.integrable f.integrable

lemma actualCuspidalPoint_prefix (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) :
    ((actualCuspidalPoint W hGraph R g n X).count ActualOperator.LowEnergy
      (ModelGap.lowPrefixWindow t ht):ENNReal)=
      ActualCuspidalExclusion.sourceCuspWindow W hGraph g n t X:=by
  rw [←PointMeasure.count_spec]
  by_cases hs:WP.Stable g n
  · simp only [actualCuspidalPoint,ActualCuspidalExclusion.sourceCuspWindow,dite_eq_left hs]
    rfl
  · simp only [actualCuspidalPoint,ActualCuspidalExclusion.sourceCuspWindow,dite_eq_right hs,
      zeroLowPoint]
    rfl

include R in
lemma sourceCuspWindow_lt_top (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) :
    ActualCuspidalExclusion.sourceCuspWindow W hGraph g n t X<⊤:=by
  rw [←actualCuspidalPoint_prefix W hGraph R g n t ht X]
  exact ENNReal.natCast_lt_top _

include R in
lemma sourceCuspWindow_real_integrable (g n:ℕ)(t:ℝ)(ht:t<1/4) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      (ActualCuspidalExclusion.sourceCuspWindow W hGraph g n t X).toReal)
      (wpProbability G g n):=by
  apply (source_positive_count_integrable W hGraph R g n t).mono'
    (ActualCuspidalExclusion.sourceCuspWindow_measurable W hGraph R g n t ht).ennreal_toReal.aestronglyMeasurable
  apply Eventually.of_forall
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono (sourcePositiveCount_ne_top W hGraph R g n t X)
  exact (ActualCuspidalExclusion.sourceCuspWindow_le_total W hGraph R g n t ht X).trans_eq
    (sourcePositiveCountNat_cast W hGraph R g n t ht X)

/-- A deterministic signed compact statistic is controlled by the SAME actual
cuspidal window, prior to taking any expectation. -/
lemma cusp_compact_expectation_norm_bound (g n:ℕ)(f:C_c(ActualOperator.LowEnergy,ℝ))
    (t:ℝ)(ht:t<1/4)
    (hs:Function.support (f:ActualOperator.LowEnergy→ℝ)⊆{e|e.val≤t}) :
    ‖∫X:G.Moduli g n (fun _=>0),
      (∫e,f e ∂(actualCuspidalPoint W hGraph R g n X).toMeasure) ∂wpProbability G g n‖≤
      ‖f.toBoundedContinuousFunction‖*
        (∫⁻X:G.Moduli g n (fun _=>0),
          ActualCuspidalExclusion.sourceCuspWindow W hGraph g n t X ∂wpProbability G g n).toReal:=by
  have hbound:∀X:G.Moduli g n (fun _=>0),
      ‖∫e,f e ∂(actualCuspidalPoint W hGraph R g n X).toMeasure‖≤
        ‖f.toBoundedContinuousFunction‖*
        (ActualCuspidalExclusion.sourceCuspWindow W hGraph g n t X).toReal:=by
    intro X
    have h:=pointMeasure_integral_norm_le_count f.toBoundedContinuousFunction.norm_coe_le_norm
      (ModelGap.lowPrefixWindow t ht) hs (actualCuspidalPoint W hGraph R g n X)
    have he:=congrArg ENNReal.toReal (actualCuspidalPoint_prefix W hGraph R g n t ht X)
    simp only [ENNReal.toReal_natCast] at he
    exact h.trans_eq (congrArg (‖f.toBoundedContinuousFunction‖*·) he)
  calc
    _ ≤ ∫X:G.Moduli g n (fun _=>0),
      ‖∫e,f e ∂(actualCuspidalPoint W hGraph R g n X).toMeasure‖ ∂wpProbability G g n:=
        norm_integral_le_integral_norm _
    _ ≤ ∫X:G.Moduli g n (fun _=>0),‖f.toBoundedContinuousFunction‖*
      (ActualCuspidalExclusion.sourceCuspWindow W hGraph g n t X).toReal ∂wpProbability G g n:=
        integral_mono (cuspidal_compact_test_integrable W hGraph R g n f).norm
          ((sourceCuspWindow_real_integrable W hGraph R g n t ht).const_mul _) hbound
    _ = _:=by
      rw [integral_const_mul,integral_toReal
        (ActualCuspidalExclusion.sourceCuspWindow_measurable W hGraph R g n t ht).aemeasurable
        (Eventually.of_forall (sourceCuspWindow_lt_top W hGraph R g n t ht))]

end WP.V5.Stage1.CriticalSplit
