import Papers.WP.Proof.Spectral.Huang.ActualPrefix.FinitePrefix
import Papers.WP.Proof.Spectral.Huang.ActualDomination.MeanUpper

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualPrefix
open Set MeasureTheory WP.External CriticalMeanProof ActualDomination
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
include RH

/-- Actual full multiplicity is dominated by the literal SAME-source smooth
statistic, with a finite positive spectral window. -/
theorem actual_point_prefix_le_smooth_statistic (R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(t u:ℝ)(ht4:t < 1/4)(hu4:u < 1/4)(htu:t ≤ u)
    (ψ:ℝ→ℝ)(hψ:∀x,0 ≤ ψ x)
    (hone:∀ell,0 < ell → ell ≤ t → 1 ≤ ψ (exceptionalMultiplier b ell))
    (hzero:∀ell,u < ell → ell < 1/4 → ψ (exceptionalMultiplier b ell)=0)
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0)) :
    (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
      {e | e.val ≤ t} ≤ ENNReal.ofReal (exceptionalStatistic S b X ψ) := by
  change ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
    {e | e.val ≤ t} ≤ _
  calc
    _ ≤ (huangPositiveCount S X t:ENNReal):=
      actual_low_measure_le_huang_count A B W hGraph S RH g n hs X t ht4
    _ = ENNReal.ofReal (huangPositiveCount S X t:ℝ):=by simp
    _ ≤ _:=ENNReal.ofReal_le_ofReal
      (huang_count_le_exceptional_statistic S RH b X t u ht4 hu4 htu ψ hψ hone hzero)

/-- Genuinely constructed test supply before every original surface. No
majorant, error or expected-count bound is supplied as a field. -/
theorem actual_prefix_smooth_majorant_between (R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(t u:ℝ)(ht:0 < t)(htu:t < u)(hu4:u < 1/4) :
    ∃ ψ:ℝ→ℝ,ExceptionalTest ψ ∧
      (∀x,0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      ∀ (g n:ℕ)(hs:WP.Stable g n),
      (∀X:G.Moduli g n (fun _=>0),
        (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
          {e | e.val ≤ t} ≤ ENNReal.ofReal (exceptionalStatistic S b X ψ)) ∧
      ((∫⁻X,(actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
          {e | e.val ≤ t} ∂wpProbability G g n) ≤
        ∫⁻X,ENNReal.ofReal (exceptionalStatistic S b X ψ) ∂wpProbability G g n) := by
  have ht4:t < 1/4:=htu.trans hu4
  obtain ⟨ψ,hψ,hbounds,hone,hzero⟩:=prefix_smooth_test_between b t u ht htu hu4
  refine ⟨ψ,hψ,hbounds,?_⟩
  intro g n hs
  have hpoint:=actual_point_prefix_le_smooth_statistic A B W hGraph S RH R b t u ht4 hu4 htu.le
    ψ (fun x=>(hbounds x).1) (fun ell hp hel=>le_of_eq (hone ell hp.le hel).symm) hzero g n hs
  exact ⟨hpoint,lintegral_mono hpoint⟩

omit RH

/-- Ordinary integration of an OWN pointwise comparison. When the established
normal smooth-mean producer supplies hI, this proves real count integrability
and the expected-prefix bound without any infinity.toReal=0 shortcut. -/
theorem actual_prefix_integrable_of_smooth_statistic (R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(t:ℝ)(ψ:ℝ→ℝ)(hψ:∀x,0 ≤ ψ x)(g n:ℕ)(hs:WP.Stable g n)
    (hI:Integrable (fun X:G.Moduli g n (fun _=>0)=>exceptionalStatistic S b X ψ) (wpProbability G g n))
    (hpoint:∀X:G.Moduli g n (fun _=>0),
      (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
        {e | e.val ≤ t} ≤ ENNReal.ofReal (exceptionalStatistic S b X ψ)) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      ((actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
        {e | e.val ≤ t}).toReal) (wpProbability G g n) ∧
      (∫X,((actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
        {e | e.val ≤ t}).toReal ∂wpProbability G g n) ≤ expectedExceptionalStatistic G S b g n ψ := by
  let : LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  have hm:Measurable (fun X:G.Moduli g n (fun _=>0)=>
      ((actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
        {e | e.val ≤ t}).toReal):=
    ((WP.Probability.pointMeasure_borel_eval_measurable
      (measurableSet_le measurable_subtype_coe measurable_const)).comp (R.lowMeasurable g n hs)).ennreal_toReal
  have hb:∀X:G.Moduli g n (fun _=>0),
      ((actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
        {e | e.val ≤ t}).toReal ≤ exceptionalStatistic S b X ψ:=by
    intro X
    have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpoint X)
    have hn:0 ≤ exceptionalStatistic S b X ψ:=
      tsum_nonneg (fun j=>exceptionalTerm_nonneg S b X ψ hψ j)
    exact hh.trans_eq (ENNReal.toReal_ofReal hn)
  have hi:=hI.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun X=>by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact hb X)
  exact ⟨hi,integral_mono hi hI hb⟩

include RH

/-- One actual test before ALL stable surfaces, with the pointwise and honest
integral comparisons supplied internally. Normal10's proved smooth-test
integrability is the only analytic input needed by the last implication. -/
theorem actual_prefix_smooth_expected_upper (R:SpectralClassicalRegularity W hGraph)
    (b:HuangBump)(t u:ℝ)(ht:0 < t)(htu:t < u)(hu4:u < 1/4) :
    ∃ ψ:ℝ→ℝ,ExceptionalTest ψ ∧ (∀x,0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      ∀ (g n:ℕ)(hs:WP.Stable g n),
      (∀X:G.Moduli g n (fun _=>0),
        (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
          {e | e.val ≤ t} ≤ ENNReal.ofReal (exceptionalStatistic S b X ψ)) ∧
      (Integrable (fun X:G.Moduli g n (fun _=>0)=>exceptionalStatistic S b X ψ) (wpProbability G g n) →
        Integrable (fun X:G.Moduli g n (fun _=>0)=>
          ((actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
            {e | e.val ≤ t}).toReal) (wpProbability G g n) ∧
          (∫X,((actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
            {e | e.val ≤ t}).toReal ∂wpProbability G g n) ≤ expectedExceptionalStatistic G S b g n ψ) := by
  obtain ⟨ψ,hψ,hbounds,hall⟩:=actual_prefix_smooth_majorant_between A B W hGraph S RH R b t u ht htu hu4
  refine ⟨ψ,hψ,hbounds,?_⟩
  intro g n hs
  have hp:=(hall g n hs).1
  exact ⟨hp,fun hI=>actual_prefix_integrable_of_smooth_statistic A B W hGraph S R b t ψ
    (fun x=>(hbounds x).1) g n hs hI hp⟩

end WP.V5.Spectral.ActualPrefix
