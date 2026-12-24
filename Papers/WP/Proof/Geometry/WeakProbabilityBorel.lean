import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.LawMixtures
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A countable subbasis of the weak probability topology, using
finite unions of a countable basis and rational mass thresholds. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter TopologicalSpace MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.MeasuredProbability

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private def basisUnion (U : ℕ → Set X) (s : Finset ℕ) : Set X :=
  ⋃ i ∈ s, U i

private def massNeighborhood (U : ℕ → Set X) (a : Finset ℕ × ℚ) :
    Set (ProbabilityMeasure X) :=
  {μ | ENNReal.ofReal (a.2 : ℝ) < (μ : Measure X) (basisUnion U a.1)}

omit [SecondCountableTopology X] in
private theorem isOpen_massNeighborhood (U : ℕ → Set X) (hU : ∀ i, IsOpen (U i))
    (a : Finset ℕ × ℚ) : IsOpen (massNeighborhood U a) := by
  have hOpen : IsOpen (basisUnion U a.1) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have hLower : LowerSemicontinuous (fun μ : ProbabilityMeasure X =>
      (μ : Measure X) (basisUnion U a.1)) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro μ
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (μ := μ) (μs := id) tendsto_id hOpen
  exact hLower.isOpen_preimage _

omit [PseudoMetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem exists_finite_basisUnion_of_lt (U : ℕ → Set X)
    (hU : IsTopologicalBasis (range U)) (G : Set X) (hG : IsOpen G) (μ : Measure X) {t : ℝ≥0∞}
    (ht : t < μ G) : ∃ s : Finset ℕ, basisUnion U s ⊆ G ∧ t < μ (basisUnion U s) := by
  classical
  let H := {i : ℕ // U i ⊆ G}
  let V (s : Finset H) : Set X := ⋃ i ∈ s, U i.val
  have hVG (s : Finset H) : V s ⊆ G := iUnion₂_subset fun i _ => i.property
  have hCover : (⋃ s, V s) = G := by
    refine subset_antisymm (iUnion_subset hVG) ?_
    intro x hx
    obtain ⟨_,⟨n,rfl⟩,hx',hn⟩ := hU.exists_subset_of_mem_open hx hG
    let i : H := ⟨n,hn⟩
    exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,hx'⟩⟩
  have hDirected : Directed (· ⊆ ·) V := by
    intro a b
    refine ⟨a ∪ b, ?_,?_⟩
    · exact iUnion₂_mono' fun i hi => ⟨i,Finset.mem_union_left _ hi,subset_rfl⟩
    · exact iUnion₂_mono' fun i hi => ⟨i,Finset.mem_union_right _ hi,subset_rfl⟩
  have hSup : μ G = ⨆ s, μ (V s) := hCover ▸ hDirected.measure_iUnion
  obtain ⟨s,hs⟩ : ∃ s : Finset H, t < μ (V s) := by
    by_contra! h
    exact (not_le_of_gt ht) (hSup ▸ iSup_le h)
  let e : H ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have he : basisUnion U (s.map e) = V s := by
    ext x
    simp only [basisUnion,mem_iUnion,V,Finset.mem_map]
    constructor
    · rintro ⟨i,⟨j,hj,rfl⟩,hx⟩
      exact ⟨j,hj,hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨i.val,⟨i,hi,rfl⟩,hx⟩
  exact ⟨s.map e,he ▸ hVG s,he ▸ hs⟩

omit [SecondCountableTopology X] in
private theorem weakProbability_eq_generateFrom (U : ℕ → Set X) (hU : IsTopologicalBasis (range U)) :
    (inferInstance : TopologicalSpace (ProbabilityMeasure X)) =
      TopologicalSpace.generateFrom (range (massNeighborhood U)) := by
  let W : TopologicalSpace (ProbabilityMeasure X) := inferInstance
  let T : TopologicalSpace (ProbabilityMeasure X) := TopologicalSpace.generateFrom (range (massNeighborhood U))
  change W = T
  apply le_antisymm
  · apply le_generateFrom
    rintro S ⟨a,ha⟩
    rw [←ha]
    exact isOpen_massNeighborhood U (fun i => hU.isOpen (mem_range_self i)) a
  · apply (@continuous_id_iff_le (ProbabilityMeasure X) T W).mp
    apply (@continuous_iff_continuousAt (ProbabilityMeasure X) (ProbabilityMeasure X) T W id).mpr
    intro μ
    have hSecond : @SecondCountableTopology (ProbabilityMeasure X) T :=
      SecondCountableTopology.mk' (countable_range _)
    have : (@nhds _ T μ).IsCountablyGenerated := by
      let : TopologicalSpace (ProbabilityMeasure X) := T
      let : SecondCountableTopology (ProbabilityMeasure X) := hSecond
      infer_instance
    apply tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    apply le_of_forall_lt
    intro r hr
    have hrTop : r ≠ ⊤ := ne_top_of_lt hr
    have hmG : (μ : Measure X) G ≠ ⊤ := measure_ne_top _ _
    obtain ⟨q,hrq,hqG⟩ := exists_rat_btwn ((ENNReal.toReal_lt_toReal hrTop hmG).mpr hr)
    have hnq : (0 : ℝ) ≤ q := (ENNReal.toReal_nonneg.trans hrq.le)
    let t := ENNReal.ofReal (q : ℝ)
    have htQ : t.toReal = (q : ℝ) := ENNReal.toReal_ofReal hnq
    have htTop : t ≠ ⊤ := ENNReal.ofReal_ne_top
    have hrt : r < t := by
      apply (ENNReal.toReal_lt_toReal hrTop htTop).mp
      rwa [htQ]
    have htG : t < (μ : Measure X) G := by
      apply (ENNReal.toReal_lt_toReal htTop hmG).mp
      rwa [htQ]
    obtain ⟨s,hsG,hs⟩ := exists_finite_basisUnion_of_lt U hU G hG (μ : Measure X) htG
    have hM : μ ∈ massNeighborhood U (s,q) := hs
    have ho : @IsOpen _ T (massNeighborhood U (s,q)) := GenerateOpen.basic _ ⟨(s,q),rfl⟩
    have he : ∀ᶠ ν in (@nhds _ T μ), ν ∈ massNeighborhood U (s,q) := ho.mem_nhds hM
    apply hrt.trans_le
    apply le_liminf_of_le (by isBoundedDefault)
    exact he.mono fun ν hν => (show t < (ν : Measure X) (basisUnion U s) from hν).le.trans
      (measure_mono hsG)

theorem secondCountableTopology_probabilityMeasure : SecondCountableTopology (ProbabilityMeasure X) := by
  obtain ⟨U,hU⟩ := exists_seq_basis X
  exact Eq.mpr (congrArg (fun t => @SecondCountableTopology (ProbabilityMeasure X) t)
    (weakProbability_eq_generateFrom U hU))
    (SecondCountableTopology.mk' (countable_range _))

theorem borelSpace_probabilityMeasure : BorelSpace (ProbabilityMeasure X) := by
  obtain ⟨U,hU⟩ := exists_seq_basis X
  let : SecondCountableTopology (ProbabilityMeasure X) := secondCountableTopology_probabilityMeasure
  refine ⟨le_antisymm ?_ ?_⟩
  · have hMap : @Measurable (ProbabilityMeasure X) (Measure X) (borel (ProbabilityMeasure X)) _
        (fun μ => (μ : Measure X)) := by
      let : MeasurableSpace (ProbabilityMeasure X) := borel _
      let : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
      exact WP.V5.Local.ConformalWitness.DenseEndpoint.probability_law_toMeasure_measurable
    exact measurable_iff_comap_le.mp hMap
  · rw [borel_eq_generateFrom_of_subbasis (weakProbability_eq_generateFrom U hU)]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨a,rfl⟩
    have hB : MeasurableSet (basisUnion U a.1) := (isOpen_iUnion fun i =>
      isOpen_iUnion fun _ => hU.isOpen (mem_range_self i)).measurableSet
    exact measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp measurable_subtype_coe)

theorem firstCountableTopology_iterated_probabilityMeasure :
    letI : BorelSpace (ProbabilityMeasure X) := borelSpace_probabilityMeasure
    FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X)) := by
  let : BorelSpace (ProbabilityMeasure X) := borelSpace_probabilityMeasure
  let : SecondCountableTopology (ProbabilityMeasure X) := secondCountableTopology_probabilityMeasure
  infer_instance

end WP.V5.MeasuredProbability
