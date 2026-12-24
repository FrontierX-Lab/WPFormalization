import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.CompactStats
import Papers.WP.Proof.Probability.LowEnergyPrefixLaw.Classical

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
open WP.V5.Stage1.SharpCountMatching WP.V5.Stage1.ActualCuspidalExclusion
open WP.Probability
open scoped ENNReal _root_.Topology

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)
    (R:SpectralClassicalRegularity W hGraph)

include R in
/-- Finite-prefix simultaneous exclusion is derived from the individual
actual cusp-window bad probabilities, including the empty threshold vector. -/
lemma finite_cusp_prefix_bad_events (n:ℕ→ℕ)
    (hbad:∀t:ℝ,0<t→t<1/4→Tendsto (fun g=>(wpProbability G g (n g))
      {X|sourceCuspWindow W hGraph g (n g) t X≠0}) atTop (𝓝 0))
    (d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)) :
    (∀g,MeasurableSet (⋃i:Fin d,{X:G.Moduli g (n g) (fun _=>0)|
      sourceCuspWindow W hGraph g (n g) (t i).val X≠0})) ∧
    Tendsto (fun g=>(wpProbability G g (n g)).real
      (⋃i:Fin d,{X:G.Moduli g (n g) (fun _=>0)|
        sourceCuspWindow W hGraph g (n g) (t i).val X≠0})) atTop (𝓝 0):=by
  have hm(g:ℕ)(i:Fin d):MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|
      sourceCuspWindow W hGraph g (n g) (t i).val X≠0}:=
    ((measurableSet_singleton (0:ENNReal)).preimage
      (sourceCuspWindow_measurable W hGraph R g (n g) (t i).val (t i).property.2)).compl
  refine ⟨fun g=>MeasurableSet.iUnion (hm g),?_⟩
  have hs:Tendsto (fun g=>∑i:Fin d,(wpProbability G g (n g)).real
      {X:G.Moduli g (n g) (fun _=>0)|sourceCuspWindow W hGraph g (n g) (t i).val X≠0}) atTop (𝓝 0):=by
    have he(i:Fin d):Tendsto (fun g=>(wpProbability G g (n g)).real
        {X:G.Moduli g (n g) (fun _=>0)|sourceCuspWindow W hGraph g (n g) (t i).val X≠0}) atTop (𝓝 0):=by
      simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hbad (t i).val (t i).property.1 (t i).property.2)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _=>he i)
  apply squeeze_zero' (Eventually.of_forall fun _=>measureReal_nonneg) ?_ hs
  apply Eventually.of_forall
  intro g
  let :IsFiniteMeasure (wpProbability G g (n g)):=WP.RandomGeometry.wpProbability_isFinite G g (n g)
  exact measureReal_iUnion_fintype_le _

/-- The exact same normal spectral split converts vanishing actual cusp
prefixes into residual joint count convergence. This is a deterministic/law
transfer lemma, not a new count-law interface field. -/
lemma residual_point_law_of_actual_prefix_laws (n:ℕ→ℕ)
    (hprob:∀ᶠg in atTop,IsProbabilityMeasure (wpProbability G g (n g)))
    (hbad:∀t:ℝ,0<t→t<1/4→Tendsto (fun g=>(wpProbability G g (n g))
      {X|sourceCuspWindow W hGraph g (n g) t X≠0}) atTop (𝓝 0))
    (Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hcounts:∀(d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)),
      LawConverges (fun g=>wpProbability G g (n g))
        (fun g X i=>(sourceActualPoint W hGraph R g (n g) X).count ActualOperator.LowEnergy
          (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) Q
        (fun (ξ:PointMeasure ActualOperator.LowEnergy) i=>ξ.count ActualOperator.LowEnergy
          (ModelGap.lowPrefixWindow (t i).val (t i).property.2))) :
    LawConverges (fun g=>wpProbability G g (n g))
      (fun g=>actualResidualPoint W hGraph R g (n g)) Q id:=by
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  apply LowEnergyPrefixLaw.closed_prefix_joint_law
    (fun g=>wpProbability G g (n g)) (fun g=>actualResidualPoint W hGraph R g (n g)) hprob
    (Eventually.of_forall (fun g=>(actualResidualPoint_measurable W hGraph R g (n g)).aemeasurable)) Q
  intro d t _hnull
  have hE:=finite_cusp_prefix_bad_events W hGraph R n hbad d t
  apply lawConverges_of_eq_off_bad_events
    (fun g=>wpProbability G g (n g))
    (fun g X i=>(actualResidualPoint W hGraph R g (n g) X).count ActualOperator.LowEnergy
      (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    (fun g X i=>(sourceActualPoint W hGraph R g (n g) X).count ActualOperator.LowEnergy
      (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    (Q:Measure (PointMeasure ActualOperator.LowEnergy))
    (fun ξ i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    hprob
    (Eventually.of_forall (fun g=>(Measurable.of_eval (fun i=>
      (pointMeasure_vague_count_measurable _).comp (actualResidualPoint_measurable W hGraph R g (n g)))).aemeasurable))
    (Eventually.of_forall (fun g=>(Measurable.of_eval (fun i=>
      (pointMeasure_vague_count_measurable _).comp (sourceActualPoint_measurable W hGraph R g (n g)))).aemeasurable))
    (fun g=>⋃i:Fin d,{X:G.Moduli g (n g) (fun _=>0)|sourceCuspWindow W hGraph g (n g) (t i).val X≠0})
    (Eventually.of_forall hE.1) ?_ hE.2 (hcounts d t)
  apply Eventually.of_forall
  intro g X hX
  funext i
  have hc:sourceCuspWindow W hGraph g (n g) (t i).val X=0:=by
    by_contra hn
    exact hX (mem_iUnion.mpr ⟨i,hn⟩)
  have he:=actualCuspidalPoint_prefix W hGraph R g (n g) (t i).val (t i).property.2 X
  rw [hc] at he
  have hz:(actualCuspidalPoint W hGraph R g (n g) X).count ActualOperator.LowEnergy
      (ModelGap.lowPrefixWindow (t i).val (t i).property.2)=0:=by exact_mod_cast he
  rw [sourceActualPoint_prefix,actual_source_prefix_count_split W hGraph R g (n g) (t i).val (t i).property.2 X,hz,add_zero]

/-- The actual cuspidal point measure converges to the genuine empty point
measure, rather than to an artificial zero spectral sequence. -/
lemma cuspidal_point_law_zero_of_actual_prefix_exclusion (n:ℕ→ℕ)
    (hprob:∀ᶠg in atTop,IsProbabilityMeasure (wpProbability G g (n g)))
    (hbad:∀t:ℝ,0<t→t<1/4→Tendsto (fun g=>(wpProbability G g (n g))
      {X|sourceCuspWindow W hGraph g (n g) t X≠0}) atTop (𝓝 0)) :
    LawConverges (fun g=>wpProbability G g (n g))
      (fun g=>actualCuspidalPoint W hGraph R g (n g))
      (Measure.dirac zeroLowPoint) id:=by
  let :LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
  let Q0:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy):=
    ⟨Measure.dirac zeroLowPoint,inferInstance⟩
  change LawConverges (fun g=>wpProbability G g (n g))
    (fun g=>actualCuspidalPoint W hGraph R g (n g)) (Q0:Measure (PointMeasure ActualOperator.LowEnergy)) id
  apply LowEnergyPrefixLaw.closed_prefix_joint_law
    (fun g=>wpProbability G g (n g)) (fun g=>actualCuspidalPoint W hGraph R g (n g)) hprob
    (Eventually.of_forall (fun g=>(actualCuspidalPoint_measurable W hGraph R g (n g)).aemeasurable)) Q0
  intro d t _hnull
  have hE:=finite_cusp_prefix_bad_events W hGraph R n hbad d t
  have hconstant:LawConverges (fun g=>wpProbability G g (n g))
      (fun _ _ i=>zeroLowPoint.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) (Q0:Measure (PointMeasure ActualOperator.LowEnergy))
      (fun (ξ:PointMeasure ActualOperator.LowEnergy) i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2)):=by
    intro f
    have he:∀ᶠg in atTop,(∫_X:G.Moduli g (n g) (fun _=>0),
        f (fun i=>zeroLowPoint.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
          ∂wpProbability G g (n g))=
        f (fun i=>zeroLowPoint.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2)):=by
      filter_upwards [hprob] with g hg
      let _:=hg
      simp
    have hh:(∫ξ:PointMeasure ActualOperator.LowEnergy,
        f (fun i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2)) ∂(Q0:Measure _))=
        f (fun i=>zeroLowPoint.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2)):=by
      change (∫ξ:PointMeasure ActualOperator.LowEnergy,
        f (fun i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
          ∂Measure.dirac zeroLowPoint)=_
      apply integral_dirac'
      exact (f.continuous.measurable.comp (Measurable.of_eval (fun i=>
        pointMeasure_vague_count_measurable _))).stronglyMeasurable
    rw [hh]
    exact tendsto_const_nhds.congr' (he.mono (fun _ hg=>hg.symm))
  apply lawConverges_of_eq_off_bad_events
    (fun g=>wpProbability G g (n g))
    (fun g X i=>(actualCuspidalPoint W hGraph R g (n g) X).count ActualOperator.LowEnergy
      (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    (fun _ _ i=>zeroLowPoint.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    (Q0:Measure (PointMeasure ActualOperator.LowEnergy))
    (fun ξ i=>ξ.count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow (t i).val (t i).property.2))
    hprob
    (Eventually.of_forall (fun g=>(Measurable.of_eval (fun i=>
      (pointMeasure_vague_count_measurable _).comp (actualCuspidalPoint_measurable W hGraph R g (n g)))).aemeasurable))
    (Eventually.of_forall (fun _=>aemeasurable_const))
    (fun g=>⋃i:Fin d,{X:G.Moduli g (n g) (fun _=>0)|sourceCuspWindow W hGraph g (n g) (t i).val X≠0})
    (Eventually.of_forall hE.1) ?_ hE.2 hconstant
  apply Eventually.of_forall
  intro g X hX
  funext i
  have hc:sourceCuspWindow W hGraph g (n g) (t i).val X=0:=by
    by_contra hn
    exact hX (mem_iUnion.mpr ⟨i,hn⟩)
  apply Nat.cast_injective (R:=ENNReal)
  rw [actualCuspidalPoint_prefix W hGraph R g (n g) (t i).val (t i).property.2 X,hc,
    ←PointMeasure.count_spec]
  rfl

end WP.V5.Stage1.CriticalSplit
