import Papers.WP.Proof.Probability.PoissonSimpleIntegralMoments
import Papers.WP.Proof.Probability.PointIntegralApproximation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace WP.V5.Stage1.ActualCompactMean
open Set Filter MeasureTheory WP.Probability WP.Probability.PoissonIntegral
open scoped _root_.Topology ENNReal CompactlySupported

/-- Campbell's formula for a compact continuous test on the original lcsc
point space, proved from the actual finite Poisson count laws. -/
theorem poisson_compact_test_mean {E:Type u}[TopologicalSpace E][MeasurableSpace E]
    [BorelSpace E][T2Space E][LocallyCompactSpace E][SecondCountableTopology E]
    (ν:Measure E)[IsFiniteMeasureOnCompacts ν]
    (Q:ProbabilityMeasure (PointMeasure E))(hQ:IsPoissonPointProcessLaw E ν Q)
    (f:C_c(E,ℝ)) :
    Integrable (fun ξ:PointMeasure E=>∫x,f x ∂ξ.toMeasure) Q ∧
      (∫ξ:PointMeasure E,(∫x,f x ∂ξ.toMeasure) ∂Q)=∫x,f x ∂ν:=by
  let K:Set E:=tsupport f
  have hK:IsCompact K:=f.hasCompactSupport
  let W:RelCompactBorelWindow E:=⟨K,hK.measurableSet,by rwa [hK.isClosed.closure_eq]⟩
  let C:ℝ:=‖f.toBoundedContinuousFunction‖
  have hC:0≤C:=norm_nonneg _
  have hf:Measurable (f:E→ℝ):=f.continuous.measurable
  have hb:∀x:E,‖f x‖≤C:=f.toBoundedContinuousFunction.norm_coe_le_norm
  have hs:Function.support (f:E→ℝ)⊆W.carrier:=subset_tsupport f
  have hcount:=poisson_count_memLp ν Q hQ W 1
  have hInt:Integrable (fun ξ:PointMeasure E=>∫x,f x ∂ξ.toMeasure) Q:=
    (integral_memLp_of_count_memLp Q hf hb W hs hcount).integrable (by simp)
  have hmQ:=signedSimpleApprox_expectation_tendsto Q hf hC hb W hs (hcount.integrable (by simp))
  have hmν:=signedSimpleApprox_integral_tendsto ν hf hC hb hK hs
  have hm(n:ℕ):
      (∫ξ:PointMeasure E,(∫x,signedSimpleApprox f n x ∂ξ.toMeasure) ∂Q)=
        ∫x,signedSimpleApprox f n x ∂ν:=
    poisson_simple_integral_mean ν Q hQ (signedSimpleApprox f n) K hK
      ((signedSimpleApprox_support hf n).trans hs)
  simp_rw [hm] at hmQ
  exact ⟨hInt,tendsto_nhds_unique hmQ hmν⟩

/-- The observable defining the existing vague topology is truly continuous;
no alternate topology or integral evaluation field is introduced. -/
lemma compact_pairing_continuous {E:Type u}[TopologicalSpace E][MeasurableSpace E]
    (f:C_c(E,ℝ)) : Continuous (fun ξ:PointMeasure E=>∫x,f x ∂ξ.toMeasure):=by
  have h:Continuous (fun ξ:PointMeasure E=>fun g:C_c(E,ℝ)=>∫x,g x ∂ξ.toMeasure):=
    continuous_induced_dom
  exact (continuous_apply f).comp h

end WP.V5.Stage1.ActualCompactMean
