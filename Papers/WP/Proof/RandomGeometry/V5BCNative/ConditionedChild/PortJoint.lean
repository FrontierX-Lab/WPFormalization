import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.Kernels
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.PortLive

/-! Exact joint disintegration of the SAME finite actual child array.
Keeping the complete root decoration and resampling its omitted child with
the literal size-(n-M) kernel preserves their full joint law on each actual
large-port event. No conditional-law or coupling conclusion is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ChildLaw
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

def splitPortJointMeasure (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    Measure (CompleteDecoration × FiniteTree) :=
  ((ordinaryChildLaw.prod (Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw))).restrict
    (splitPortEvent n d I)).map (fun q => (otherDecoration d I q.2,q.1))

theorem splitPortJointMeasure_eq_resample (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    splitPortJointMeasure n d I = (splitPortLiveMeasure n d I).bind (retainedChildKernel n) := by
  classical
  have hm := measurable_otherDecoration d I
  have hp : Measurable (fun q : FiniteTree × OtherChildren d.1 I => (otherDecoration d I q.2,q.1)) :=
    (hm.comp measurable_snd).prodMk measurable_fst
  ext A hA
  have hK : Measurable (fun C : CompleteDecoration => retainedChildKernel n C A) :=
    (Measure.measurable_coe hA).comp (retainedChildKernel n).measurable
  rw [splitPortJointMeasure,Measure.map_apply hp hA,
    Measure.restrict_apply (hA.preimage hp),
    Measure.prod_apply_symm ((hA.preimage hp).inter (measurableSet_splitPortEvent n d I)),
    Measure.bind_apply hA (retainedChildKernel n).measurable.aemeasurable,
    splitPortLiveMeasure_eq,lintegral_withDensity_eq_lintegral_mul _ (measurable_sideLikelihood n) hK]
  change _ = ∫⁻ C, sideLikelihood n C * retainedChildKernel n C A ∂
    ((Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)).map (otherDecoration d I))
  have hprod : Measurable (fun C : CompleteDecoration => sideLikelihood n C * retainedChildKernel n C A) :=
    (measurable_sideLikelihood n).mul hK
  rw [lintegral_map hprod hm]
  apply lintegral_congr
  intro c
  let C := otherDecoration d I c
  let M := completeSideMass C
  let S : Set FiniteTree := (fun t => (C,t)) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage (measurable_const.prodMk measurable_id)
  have he : (fun t : FiniteTree => (t,c)) ⁻¹'
      ((fun q : FiniteTree × OtherChildren d.1 I => (otherDecoration d I q.2,q.1)) ⁻¹' A ∩
        splitPortEvent n d I) =
      S ∩ {t : FiniteTree | t.1.numLeaves + M = n ∧ n/2 < t.1.numLeaves} := by
    ext t
    rfl
  rw [he,← Measure.restrict_apply hS,omitted_large_child_measure n M,
    retainedChildKernel_apply n C A hA]
  change (if n/2 < n-M then ordinaryLeafMass (n-M) • fixedSizeTreeMeasure (Real.pi/2) (n-M)
    else 0) S = sideLikelihood n C * conditionedChild (n-M) S
  by_cases h : n/2 < n-M
  · rw [if_pos h,Measure.smul_apply,smul_eq_mul,← conditionedChild_eq_fixedSize (n-M) (by omega)]
    simp [sideLikelihood,C,M,h]
  · rw [if_neg h]
    simp [sideLikelihood,C,M,h]

def portJointMeasure (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    Measure (CompleteDecoration × FiniteTree) :=
  ((Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)).restrict (portEvent n d I)).map
    (fun c => (completeForPort d.1 I (d.2,c),c I))

theorem portJointMeasure_eq_split (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    portJointMeasure n d I = splitPortJointMeasure n d I := by
  have hp : Measurable (fun q : FiniteTree × OtherChildren d.1 I => (otherDecoration d I q.2,q.1)) :=
    ((measurable_otherDecoration d I).comp measurable_snd).prodMk measurable_fst
  rw [splitPortJointMeasure,← (childrenSplit_measurePreserving d.1 I).map_eq,
    Measure.restrict_map (childrenSplit d.1 I).measurable (measurableSet_splitPortEvent n d I),
    Measure.map_map hp (childrenSplit d.1 I).measurable,splitPortEvent_preimage]
  rfl

theorem portJointMeasure_conditional_child (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    portJointMeasure n d I = (portLiveMeasure n d I).bind (retainedChildKernel n) := by
  rw [portJointMeasure_eq_split,splitPortJointMeasure_eq_resample,portLiveMeasure_eq_split]

theorem portJointMeasure_first (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    (portJointMeasure n d I).map Prod.fst = portLiveMeasure n d I := by
  have hp : Measurable (fun c : FiniteChildren d.1 => (completeForPort d.1 I (d.2,c),c I)) :=
    (measurable_completeForPortChildren d I).prodMk (measurable_pi_apply I)
  rw [portJointMeasure,Measure.map_map measurable_fst hp]
  rfl

end WP.V5.Brownian.BC.ChildLaw
