import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualCount
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount
import Papers.WP.Proof.RandomGeometry.PantsWindowIntegrability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.FixedTypeIntegrability
open Set Filter MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology CompactlySupported

lemma lowEnergyMeasure_univ_le_full_small (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ][IsCancelSMul Γ ℍ]
    (hG:GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ActualOperator.lowEnergyMeasure Γ hG univ ≤
      pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico (0:ℝ) (1/4)) := by
  classical
  rw [ActualOperator.lowEnergyMeasure,Measure.sum_apply _ MeasurableSet.univ,
    pointSpectralMeasure,Measure.sum_apply _ measurableSet_Ico]
  simp only [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑'e:ActualOperator.LowEnergy,multiplicity (ActualOperator.laplacian Γ hG) e.val := by
      apply ENNReal.tsum_le_tsum
      intro e
      split_ifs <;> simp
    _ = ∑'x:ℝ,(Ico (0:ℝ) (1/4)).indicator
        (fun x=>multiplicity (ActualOperator.laplacian Γ hG) x) x := by
      exact tsum_subtype (Ico (0:ℝ) (1/4)) (fun x:ℝ=>multiplicity (ActualOperator.laplacian Γ hG) x)
    _ = _ := by
      apply tsum_congr
      intro x
      rw [Measure.dirac_apply' _ measurableSet_Ico]
      simp only [Set.indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]


variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
  {hc:CompleteAmbient A}{B:SourceBundle A hc}(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)

/-- Fixed-type FULL positive spectral mass is bounded by its actual area/Euler
quantity. This uses the existing approved all-small-spectrum theorem, not
an eigenvalue-list or count-envelope field. -/
theorem actual_low_total_le (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0)) :
    ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) univ ≤
      ENNReal.ofReal (2*(g:ℝ)-2+(n:ℝ)) := by
  let Γ:Subgroup SL(2,ℝ):=(sourceLift W g n hs X).group
  have hf:OrbitSurface.area Γ univ≠⊤:=by
    exact measure_ne_top _ _
  have harea:OrbitSurface.area Γ univ=
      ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))):=by
    exact (lift_area_univ (literalFamily W hGraph g n hs) X).trans (B.actualArea g n hs X)
  have hpos:0<2*(g:ℝ)-2+(n:ℝ):=by
    have h:(2:ℝ)<2*(g:ℝ)+(n:ℝ):=by exact_mod_cast hs
    linarith
  have ha:(OrbitSurface.area Γ univ).toReal/(2*Real.pi)=2*(g:ℝ)-2+(n:ℝ):=by
    rw [harea,ENNReal.toReal_ofReal (mul_nonneg (by positivity) hpos.le)]
    field_simp
  have htop:=actual_topological_count_area Γ (hGraph g n hs X) hf
    (RegularizedHeat.Classical.actual_full_small_point_count Γ (hGraph g n hs X))
  rw [ha] at htop
  exact (lowEnergyMeasure_univ_le_full_small Γ (hGraph g n hs X)).trans htop

/-- A uniform fixed-type domination for every real threshold, including closed
sources and the zero threshold. The unstable convention is literally zero. -/
theorem source_positive_count_real_bound (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) :
    (sourcePositiveCount W hGraph R g n t X).toReal ≤ 2*(g:ℝ)+(n:ℝ) := by
  classical
  by_cases hs:WP.Stable g n
  · rw [sourcePositiveCount_of_stable W hGraph R g n hs]
    have hm:=measure_mono (μ:=ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hGraph g n hs X)) (subset_univ {e:ActualOperator.LowEnergy|e.val≤t})
    have hbound:=actual_low_total_le W hGraph g n hs X
    have hne:ENNReal.ofReal (2*(g:ℝ)-2+(n:ℝ))≠⊤:=ENNReal.ofReal_ne_top
    have hl:=ENNReal.toReal_mono hne (hm.trans hbound)
    have hpos:0≤2*(g:ℝ)-2+(n:ℝ):=by
      have h:(2:ℝ)<2*(g:ℝ)+(n:ℝ):=by exact_mod_cast hs
      linarith
    rw [ENNReal.toReal_ofReal hpos] at hl
    exact hl.trans (by linarith)
  · simp only [sourcePositiveCount,dite_eq_right hs,ENNReal.toReal_zero]
    positivity

/-- No large-genus hypothesis is needed for integrability at a fixed type.
In particular the stable finite prefix in MeanVagueLimit is not erased. -/
theorem source_positive_count_integrable (g n:ℕ)(t:ℝ) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>(sourcePositiveCount W hGraph R g n t X).toReal)
      (wpProbability G g n) := by
  let :IsFiniteMeasure (wpProbability G g n):=WP.RandomGeometry.wpProbability_isFinite G g n
  apply (integrable_const (2*(g:ℝ)+(n:ℝ))).mono'
    (sourcePositiveCount_measurable W hGraph R g n t).ennreal_toReal.aestronglyMeasurable
  exact Eventually.of_forall (fun X=>by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact source_positive_count_real_bound W hGraph R g n t X)

/-- Every compact continuous spectral statistic is integrable at EVERY fixed
stable type, from the actual topological bound on the SAME full multiplicity
measure. No finite stable prefix is replaced by another observable. -/
theorem stable_actual_compact_test_integrable (g n:ℕ)(hs:WP.Stable g n)
    (f:C_c(ActualOperator.LowEnergy,ℝ)) :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>∫e,f e
      ∂(actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure)
      (wpProbability G g n) := by
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  let :IsFiniteMeasure (wpProbability G g n):=WP.RandomGeometry.wpProbability_isFinite G g n
  let C:ℝ:=‖f.toBoundedContinuousFunction‖
  have hm:Measurable (fun X:G.Moduli g n (fun _=>0)=>∫e,f e
      ∂(actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure):=
    (pointMeasure_integral_measurable f.continuous.measurable).comp (R.lowMeasurable g n hs)
  apply (integrable_const (C*(2*(g:ℝ)+(n:ℝ)))).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro X
  let μ:=ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
  have hb:=actual_low_total_le W hGraph g n hs X
  let :IsFiniteMeasure μ:=⟨hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hreal:μ.real univ≤2*(g:ℝ)+(n:ℝ):=by
    have h:=source_positive_count_real_bound W hGraph R g n (1/4) X
    rw [sourcePositiveCount_of_stable W hGraph R g n hs] at h
    have he:{e:ActualOperator.LowEnergy|e.val≤1/4}=univ:=
      eq_univ_of_forall (fun e=>e.property.2.le)
    rwa [he] at h
  calc
    _ ≤ C*μ.real univ:=norm_integral_le_of_norm_le_const
      (Eventually.of_forall (fun e=>f.toBoundedContinuousFunction.norm_coe_le_norm e))
    _ ≤ C*(2*(g:ℝ)+(n:ℝ)):=mul_le_mul_of_nonneg_left hreal (norm_nonneg _)

end WP.V5.Stage1.FixedTypeIntegrability
