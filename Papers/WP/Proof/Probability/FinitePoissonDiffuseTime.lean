import Papers.WP.Proof.Probability.FinitePoissonPointMeasure
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.MarkedFirstPointDefinitions

/-! Diffuse time marginals prevent ties in actual finite iid samples and their
Poisson mixtures. No density, positivity, or restriction on the marks is assumed. -/
noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

lemma finiteSample_time_pairwise_ae (P : ProbabilityMeasure MarkedLengthSpace)
    (hP : ∀ t : ℝ≥0, (P : Measure MarkedLengthSpace) ({t} ×ˢ univ) = 0) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (P : Measure MarkedLengthSpace)),
      Pairwise (fun i j => (x i).1 ≠ (x j).1) := by
  have hdiag : MeasurableSet {p : MarkedLengthSpace × MarkedLengthSpace | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hzero : (P : Measure MarkedLengthSpace).prod P
      {p : MarkedLengthSpace × MarkedLengthSpace | p.1.1 = p.2.1} = 0 := by
    rw [Measure.prod_apply hdiag]
    have he (p : MarkedLengthSpace) :
        Prod.mk p ⁻¹' {q : MarkedLengthSpace × MarkedLengthSpace | q.1.1 = q.2.1} =
          {p.1} ×ˢ (univ : Set ℕ) := by ext q; simp [eq_comm]
    simp_rw [he, hP]
    simp
  have hi : iIndepFun (fun (i : Fin n) (x : Fin n → MarkedLengthSpace) => x i)
      (Measure.pi (fun _ : Fin n => (P : Measure MarkedLengthSpace))) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (P : Measure MarkedLengthSpace)),
        (x i).1 ≠ (x j).1 := by
    have hm := (hi.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    simp only [(measurePreserving_eval (fun _ : Fin n => (P : Measure MarkedLengthSpace)) i).map_eq,
      (measurePreserving_eval (fun _ : Fin n => (P : Measure MarkedLengthSpace)) j).map_eq] at hm
    have hz := congrArg
      (fun μ : Measure (MarkedLengthSpace × MarkedLengthSpace) =>
        μ {p | p.1.1 = p.2.1}) hm
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag,
      hzero] at hz
    apply ae_iff.mpr
    simpa only [Set.preimage_ofPred_eq, not_not] using hz
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
  · exact (hpair i j hij).mono fun _ hx _ => hx

lemma finiteSamplePointMeasure_time_fiber_le_one {n : ℕ} (x : Fin n → MarkedLengthSpace)
    (hx : Pairwise (fun i j => (x i).1 ≠ (x j).1)) (t : ℝ≥0) :
    (finiteSamplePointMeasure x).toMeasure ({t} ×ˢ univ) ≤ 1 := by
  classical
  change (∑ i, Measure.dirac (x i)) ({t} ×ˢ univ) ≤ 1
  rw [Measure.finsetSum_apply]
  by_cases h : ∃ i, (x i).1 = t
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [Measure.dirac_apply' _ ((measurableSet_singleton t).prod MeasurableSet.univ), hi]
    · intro j _ hji
      have hj : (x j).1 ≠ t := by simpa only [← hi] using hx hji
      simp [Measure.dirac_apply' _ ((measurableSet_singleton t).prod MeasurableSet.univ), hj]
    · simp
  · have hz (i : Fin n) : (x i).1 ≠ t := fun hi => h ⟨i, hi⟩
    simp [Measure.dirac_apply' _ ((measurableSet_singleton t).prod MeasurableSet.univ), hz]

/-- A Borel set of configurations represented by finite samples with distinct
times. Working with this set avoids an uncountable measurability assertion. -/
def finiteDistinctTimeConfigurations : Set (PointMeasure MarkedLengthSpace) :=
  ⋃ n : ℕ, finiteSamplePointMeasure ''
    {x : Fin n → MarkedLengthSpace | Pairwise (fun i j => (x i).1 ≠ (x j).1)}

lemma finiteDistinctTimeConfigurations_measurable :
    MeasurableSet finiteDistinctTimeConfigurations := by
  let : MetrizableSpace (PointMeasure MarkedLengthSpace) :=
    (pointMeasure_vague_metrizable_secondCountable MarkedLengthSpace).1
  apply MeasurableSet.iUnion
  intro n
  have ho : IsOpen {x : Fin n → MarkedLengthSpace |
      Pairwise (fun i j => (x i).1 ≠ (x j).1)} := by
    simp only [Pairwise, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
      (continuous_fst.comp (continuous_apply j))
  let : LocallyCompactSpace {x : Fin n → MarkedLengthSpace |
      Pairwise (fun i j => (x i).1 ≠ (x j).1)} := ho.locallyCompactSpace
  have hs : IsSigmaCompact {x : Fin n → MarkedLengthSpace |
      Pairwise (fun i j => (x i).1 ≠ (x j).1)} :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hK, hcover⟩ := hs.image (finiteSamplePointMeasure_continuous n)
  rw [← hcover]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet

lemma finiteDistinctTimeConfigurations_fiber_le_one {ξ : PointMeasure MarkedLengthSpace}
    (hξ : ξ ∈ finiteDistinctTimeConfigurations) (t : ℝ≥0) :
    ξ.toMeasure ({t} ×ˢ univ) ≤ 1 := by
  obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hξ
  exact finiteSamplePointMeasure_time_fiber_le_one x hx t

lemma finiteSampleLaw_mem_distinctTime_ae (P : ProbabilityMeasure MarkedLengthSpace)
    (hP : ∀ t : ℝ≥0, (P : Measure MarkedLengthSpace) ({t} ×ˢ univ) = 0) (n : ℕ) :
    ∀ᵐ ξ ∂(finiteSampleLaw P n : Measure (PointMeasure MarkedLengthSpace)),
      ξ ∈ finiteDistinctTimeConfigurations := by
  change ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin n => (P : Measure MarkedLengthSpace))).map
    finiteSamplePointMeasure, ξ ∈ finiteDistinctTimeConfigurations
  apply (ae_map_iff (finiteSamplePointMeasure_continuous n).measurable.aemeasurable
    finiteDistinctTimeConfigurations_measurable).mpr
  exact (finiteSample_time_pairwise_ae P hP n).mono fun x hx =>
    mem_iUnion.mpr ⟨n, mem_image_of_mem _ hx⟩

lemma finitePoissonPointMeasureLaw_mem_distinctTime_ae
    (r : ℝ≥0) (P : ProbabilityMeasure MarkedLengthSpace)
    (hP : ∀ t : ℝ≥0, (P : Measure MarkedLengthSpace) ({t} ×ˢ univ) = 0) :
    ∀ᵐ ξ ∂(finitePoissonPointMeasureLaw r P : Measure (PointMeasure MarkedLengthSpace)),
      ξ ∈ finiteDistinctTimeConfigurations := by
  apply ae_iff.mpr
  change ((poissonMeasure r).bind
    (fun n => (finiteSampleLaw P n : Measure (PointMeasure MarkedLengthSpace))))
      finiteDistinctTimeConfigurationsᶜ = 0
  rw [Measure.bind_apply finiteDistinctTimeConfigurations_measurable.compl
    (measurable_of_countable _).aemeasurable]
  have hz (n : ℕ) : (finiteSampleLaw P n : Measure (PointMeasure MarkedLengthSpace))
      finiteDistinctTimeConfigurationsᶜ = 0 :=
    ae_iff.mp (finiteSampleLaw_mem_distinctTime_ae P hP n)
  simp_rw [hz]
  simp

lemma finitePoissonPointMeasureLaw_time_fiber_le_one_ae
    (r : ℝ≥0) (P : ProbabilityMeasure MarkedLengthSpace)
    (hP : ∀ t : ℝ≥0, (P : Measure MarkedLengthSpace) ({t} ×ˢ univ) = 0) :
    ∀ᵐ ξ ∂(finitePoissonPointMeasureLaw r P : Measure (PointMeasure MarkedLengthSpace)),
      ∀ t : ℝ≥0, ξ.toMeasure ({t} ×ˢ univ) ≤ 1 :=
  (finitePoissonPointMeasureLaw_mem_distinctTime_ae r P hP).mono
    fun _ hξ t => finiteDistinctTimeConfigurations_fiber_le_one hξ t

lemma finiteIntensityPoissonLaw_time_fiber_le_one_ae
    (ν : Measure MarkedLengthSpace) [IsFiniteMeasure ν]
    (hν : ∀ t : ℝ≥0, ν ({t} ×ˢ univ) = 0) :
    ∀ᵐ ξ ∂(finiteIntensityPoissonLaw ν : Measure (PointMeasure MarkedLengthSpace)),
      ∀ t : ℝ≥0, ξ.toMeasure ({t} ×ˢ univ) ≤ 1 := by
  by_cases h0 : ν univ = 0
  · have hz : ∀ᵐ ξ ∂(Measure.dirac (emptyPointMeasure : PointMeasure MarkedLengthSpace)),
        ξ ∈ finiteDistinctTimeConfigurations := by
      apply (ae_dirac_iff finiteDistinctTimeConfigurations_measurable).mpr
      apply mem_iUnion.mpr
      refine ⟨0, (fun i : Fin 0 => Fin.elim0 i), ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · exact finiteSamplePointMeasure_zero _
    simp only [finiteIntensityPoissonLaw, h0, ↓reduceDIte, emptyPointProcessLaw]
    exact hz.mono fun _ hξ t => finiteDistinctTimeConfigurations_fiber_le_one hξ t
  · simp only [finiteIntensityPoissonLaw, dite_eq_right h0]
    apply finitePoissonPointMeasureLaw_time_fiber_le_one_ae
    intro t
    change ((ν univ)⁻¹ • ν) ({t} ×ˢ univ) = 0
    simp [Measure.smul_apply, hν]

end WP.Probability
