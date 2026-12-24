import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.EarliestCut
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.AngularStopping

/-! Countable decomposition at the actual earliest two-step cut. Finiteness
comes from the previously proved geometric avoidance bound on the SAME Source. -/
noncomputable section
namespace WP.V5.Brownian.BC.FixedCutProduct
open Common Common.Followup RootCone SourceTail FirstHalfFactor MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

lemma earliestCutEvent_pairwise : Pairwise (fun i j => Disjoint (earliestCutEvent i) (earliestCutEvent j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact (hj.1 i hij) ⟨hi.2.1,hi.2.2⟩
  · exact (hi.1 j hji) ⟨hj.2.1,hj.2.2⟩

lemma exists_earliestCutEvent (ω : Trajectory)
    (h : ∃ i,continuationType (ω i)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (ω (i+1))+continuationType (ω (i+1))) :
    ∃ i,ω∈earliestCutEvent i := by
  classical
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  intro j hj
  exact Nat.find_min h hj

lemma source_ae_earliestCutEvent (θ : SpineType) (T : ClassicalSpineSource θ) :
    ∀ᵐ ω ∂sourceTrajectoryLaw θ T,ω∈⋃ h,earliestCutEvent h := by
  unfold sourceTrajectoryLaw
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (MeasurableSet.iUnion measurableSet_earliestCutEvent)).mpr
  filter_upwards [WP.V5.Brownian.SpineCut.actual_source_ae_cross θ T] with w hw
  obtain ⟨i,hi⟩ := hw
  have hc := WP.V5.Brownian.SpineCut.goodPair_angularCut θ w (2*i) hi
  obtain ⟨j,hj⟩ := exists_earliestCutEvent w.val ⟨2*i,hc⟩
  exact mem_iUnion.mpr ⟨j,hj⟩

/-- Genuine τ-sum on the original complete-side-tree source, including θ=0.
There is no strong-Markov premise and no discarded exceptional mass. -/
theorem source_eq_sum_earliest_restrictions (θ : SpineType) (T : ClassicalSpineSource θ) :
    sourceTrajectoryLaw θ T =
      Measure.sum (fun h => (sourceTrajectoryLaw θ T).restrict (earliestCutEvent h)) := by
  rw [←Measure.restrict_iUnion earliestCutEvent_pairwise measurableSet_earliestCutEvent]
  exact (Measure.restrict_eq_self_of_ae_mem (source_ae_earliestCutEvent θ T)).symm

abbrev CutRecord := (h : ℕ) × PrefixData (h+1)

def recordMk (h : ℕ) (p : PrefixData (h+1)) : CutRecord := ⟨h,p⟩

def cutRecordMeasure (θ : SpineType) : Measure CutRecord :=
  Measure.sum (fun h => (earliestPrefixMeasure h θ).map (recordMk h))

/-- Literal stopped recording by its disjoint first-cut events. Each record
contains its complete retained prefix and the WHOLE surviving child. -/
def recordedCutLaw (θ : SpineType) (T : ClassicalSpineSource θ) : Measure (CutRecord × Trajectory) :=
  Measure.sum (fun h => ((sourceTrajectoryLaw θ T).restrict (earliestCutEvent h)).map
    (fun ω => ((recordMk h (takePrefix (h+1) ω) : CutRecord),shiftBy (h+1) ω)))

lemma measurable_recordMk (h : ℕ) : Measurable (recordMk h : PrefixData (h+1) → CutRecord) :=
  Measurable.of_le_map (iInf_le _ h)

lemma measurable_recordEmbedding (h : ℕ) :
    Measurable (fun q : PrefixData (h+1) × Trajectory => ((recordMk h q.1 : CutRecord),q.2)) :=
  ((measurable_recordMk h).comp measurable_fst).prodMk measurable_snd

lemma measurable_recordAt (h : ℕ) :
    Measurable (fun ω : Trajectory => ((recordMk h (takePrefix (h+1) ω) : CutRecord),shiftBy (h+1) ω)) :=
  (measurable_recordEmbedding h).comp (measurable_splitAt (h+1))

/-- Exact independence of the stopped prefix record and ordinary π/2 child,
proved by countably summing the deterministic-index products. -/
theorem recordedCutLaw_product (S : SourceFamily) (θ : SpineType) (T : ClassicalSpineSource θ) :
    recordedCutLaw θ T = (cutRecordMeasure θ).prod (sourceTrajectoryLaw halfType (S halfType)) := by
  have hν : IsProbabilityMeasure (sourceTrajectoryLaw halfType (S halfType)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  rw [recordedCutLaw,cutRecordMeasure,Measure.prod_sum_left]
  apply congrArg Measure.sum
  funext h
  have hp : IsProbabilityMeasure (prefixMeasure (h+1) θ.val) := prefixMeasure_probability θ T _
  let : SFinite (prefixMeasure (h+1) θ.val) := probability_sfinite _ hp
  let : SFinite (earliestPrefixMeasure h θ) := by
    unfold earliestPrefixMeasure cutPrefixMeasure
    infer_instance
  change Measure.map ((fun q : PrefixData (h+1) × Trajectory =>
    ((recordMk h q.1 : CutRecord),q.2)) ∘ splitAt (h+1)) _ = _
  rw [←Measure.map_map (measurable_recordEmbedding h) (measurable_splitAt (h+1)),
    source_earliest_cut_product S h θ T]
  exact (Measure.map_prod_map _ _ (measurable_recordMk h) measurable_id).symm.trans (by rw [Measure.map_id])

/-- The countable stopped recording loses no mass. -/
theorem recordedCutLaw_probability (θ : SpineType) (T : ClassicalSpineSource θ) :
    IsProbabilityMeasure (recordedCutLaw θ T) := by
  constructor
  rw [recordedCutLaw,Measure.sum_apply _ MeasurableSet.univ]
  have hs := congrArg (fun μ : Measure Trajectory => μ univ) (source_eq_sum_earliest_restrictions θ T)
  have hp : IsProbabilityMeasure (sourceTrajectoryLaw θ T) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr T.isProbability
  rw [measure_univ,Measure.sum_apply _ MeasurableSet.univ] at hs
  trans ∑' h,((sourceTrajectoryLaw θ T).restrict (earliestCutEvent h)) univ
  · apply tsum_congr
    intro h
    rw [Measure.map_apply (measurable_recordAt h) MeasurableSet.univ,preimage_univ]
  · exact hs.symm

/-- The retained-record marginal is a probability on the literal sigma of
all possible finite cut-parent prefixes. No root-area bias is present. -/
theorem cutRecordMeasure_probability (S : SourceFamily) (θ : SpineType)
    (T : ClassicalSpineSource θ) : IsProbabilityMeasure (cutRecordMeasure θ) := by
  have hp := recordedCutLaw_probability θ T
  have hmass := hp.measure_univ
  have hν : IsProbabilityMeasure (sourceTrajectoryLaw halfType (S halfType)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  rw [recordedCutLaw_product S θ T,←univ_prod_univ,Measure.prod_prod,
    (show sourceTrajectoryLaw halfType (S halfType) univ=1 from measure_univ),mul_one] at hmass
  exact ⟨hmass⟩

end WP.V5.Brownian.BC.FixedCutProduct
