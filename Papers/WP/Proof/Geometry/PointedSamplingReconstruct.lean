import Papers.WP.Proof.Geometry.PointedSamplingPair

/-! Reconstruction of the entire marked support from matched dense samples. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

theorem empirical_map {A B : Type*} [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (p : ℕ → A) (n : ℕ) (f : A → B) (hf : Measurable f) :
    (empirical p n).map f = empirical (f ∘ p) n := by
  apply Subtype.ext
  change ((empirical p n).toMeasure.map f) = (empirical (f ∘ p) n).toMeasure
  ext s hs
  rw [Measure.map_apply hf hs]
  simp only [empirical,ProbabilityMeasure.toMeasure,Measure.smul_apply,Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f (p i) ∈ s <;> simp [Measure.dirac_apply, Set.indicator, h]

private lemma empirical_support {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {p : ℕ → A} {μ : ProbabilityMeasure A}
    (h : Tendsto (empirical p) atTop (𝓝 μ)) :
    μ.toMeasure.support ⊆ closure (range p) := by
  apply Measure.support_subset_of_isClosed isClosed_closure
  change μ.toMeasure (closure (range p))ᶜ = 0
  have hzero (n : ℕ) : (empirical p n).toMeasure (closure (range p))ᶜ = 0 := by
    simp only [empirical,ProbabilityMeasure.toMeasure,Measure.smul_apply,
      Measure.finsetSum_apply,smul_eq_mul]
    have hp (i : ℕ) : p i ∈ closure (range p) := subset_closure ⟨i,rfl⟩
    simp [Measure.dirac_apply,Set.indicator,hp]
  apply nonpos_iff_eq_zero.mp
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    isClosed_closure.isOpen_compl).trans
  simp [hzero]

theorem augmented_dense (X : PolishPointedProbability) (p : ℕ → Support X)
    (h : Tendsto (empirical p) atTop (𝓝 (supportLaw X))) : DenseRange (augmented X p) := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_subtype_val : Continuous (Subtype.val : Support X → X))
  simp only [empirical_map p _ _ measurable_subtype_coe] at h1
  have h2 := empirical_support h1
  rw [ProbabilityMeasure.toMeasure_map,supportLaw_map] at h2
  intro x
  rcases x.property with hx | hx
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (h2 hx) ε hε
    exact ⟨augmented X p (some i),⟨some i,rfl⟩,hi⟩
  · have he : base X = x := Subtype.ext (Eq.symm hx)
    exact subset_closure ⟨none,he⟩

open UniformSpace

private theorem dense_completion {I : Type*} [PseudoMetricSpace I]
    {A : Type*} [MetricSpace A] [CompleteSpace A] {p : I → A}
    (h : Isometry p) (hd : DenseRange p) :
    ∃ e : Completion I ≃ᵢ A, ∀ i : I, e i = p i := by
  have he := h.completion_extension
  have hu : Surjective (Completion.extension p) := by
    intro x
    apply closure_minimal _ he.isClosedEmbedding.isClosed_range (hd x)
    rintro _ ⟨i,rfl⟩
    exact ⟨i,Completion.extension_coe h.uniformContinuous i⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨he.injective,hu⟩,he⟩,
    fun i => Completion.extension_coe h.uniformContinuous i⟩

private theorem dense_match {A B I : Type*} [MetricSpace A] [MetricSpace B]
    [CompleteSpace A] [CompleteSpace B] (p : I → A) (q : I → B)
    (hp : DenseRange p) (hq : DenseRange q)
    (hd : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ e : A ≃ᵢ B, ∀ i, e (p i) = q i := by
  let _ : PseudoMetricSpace I := PseudoMetricSpace.induced p inferInstance
  have h : Isometry p := Isometry.of_dist_eq fun _ _ => rfl
  have h' : Isometry q := Isometry.of_dist_eq fun i j => (hd i j).symm
  obtain ⟨e,he⟩ := dense_completion h hp
  obtain ⟨f,hf⟩ := dense_completion h' hq
  refine ⟨e.symm.trans f,?_⟩
  intro i
  rw [← he,← hf,IsometryEquiv.trans_apply,e.symm_apply_apply]

theorem deterministic (X Y : PolishPointedProbability)
    (h : ∀ k, finiteSampleLaw X k = finiteSampleLaw Y k) :
    RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := by
  obtain ⟨p,q,hp,hq,hd⟩ := matching_sequences X Y h
  obtain ⟨e,he⟩ := dense_match _ _ (augmented_dense X p hp) (augmented_dense Y q hq) hd
  refine ⟨e,he none,?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp e.continuous
  have heq : e ∘ p = q := funext fun i => he (some i)
  simp only [empirical_map p _ _ e.continuous.measurable,heq] at hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm hq)

end WP.V5.MeasuredGeometry.Sampling
