import Papers.WP.Proof.Probability.PoissonSplitting
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Papers.WP.Proof.Probability.FinitePoissonSums
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped Topology CompactlySupported ENNReal NNReal Classical

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- The finite counting measure of an ordered sample, retaining multiplicities. -/
def finiteSamplePointMeasure {n : ℕ} (x : Fin n → E) : PointMeasure E where
  toMeasure := ∑ i, Measure.dirac (x i)
  locallyFinite := by infer_instance
  regular := by infer_instance
  integerOnRelCompact := by
    classical
    intro B hB _
    refine ⟨∑ i : Fin n, if x i ∈ B then 1 else 0, ?_⟩
    simp only [Measure.finsetSum_apply, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i ∈ B <;> simp [Measure.dirac_apply' _ hB, hi]

lemma finiteSamplePointMeasure_count {n : ℕ} (x : Fin n → E)
    (B : RelCompactBorelWindow E) :
    (finiteSamplePointMeasure x).count E B = ∑ i : Fin n, if x i ∈ B.carrier then 1 else 0 := by
  classical
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec]
  change (∑ i, Measure.dirac (x i)) B.carrier = _
  simp only [Measure.finsetSum_apply, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i ∈ B.carrier <;> simp [Measure.dirac_apply' _ B.measurableSet, hi]

lemma finiteSamplePointMeasure_integral {n : ℕ} (x : Fin n → E) (f : C_c(E, ℝ)) :
    (∫ z, f z ∂(finiteSamplePointMeasure x).toMeasure) = ∑ i, f (x i) := by
  change (∫ z, f z ∂(∑ i, Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure (f := fun z => f z)
    (μ := fun i : Fin n => Measure.dirac (x i)) (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

lemma finiteSamplePointMeasure_continuous (n : ℕ) :
    Continuous (finiteSamplePointMeasure : (Fin n → E) → PointMeasure E) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  simp only [Function.comp_def, finiteSamplePointMeasure_integral]
  exact continuous_finsetSum Finset.univ (fun i _ => f.continuous.comp (continuous_apply i))

/-- The actual law of a fixed-size iid sample as a vague-Borel point measure. -/
def finiteSampleLaw (P : ProbabilityMeasure E) (n : ℕ) : ProbabilityMeasure (PointMeasure E) :=
  ⟨(Measure.pi (fun _ : Fin n => (P : Measure E))).map finiteSamplePointMeasure, inferInstance⟩

/-- A Poisson number of iid points. This is an actual probability measure on
vague-Borel point measures; its independent-count property is a separate theorem. -/
def finitePoissonPointMeasureLaw (r : ℝ≥0) (P : ProbabilityMeasure E) :
    ProbabilityMeasure (PointMeasure E) :=
  ⟨(poissonMeasure r).bind (fun n => (finiteSampleLaw P n : Measure (PointMeasure E))),
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)⟩


omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma pointMeasure_eq_of_toMeasure_eq {ξ η : PointMeasure E}
    (h : ξ.toMeasure = η.toMeasure) : ξ = η := by
  cases ξ
  cases η
  cases h
  rfl

/-- The empty configuration, including on the empty underlying space. -/
def emptyPointMeasure : PointMeasure E where
  toMeasure := 0
  locallyFinite := inferInstance
  regular := inferInstance
  integerOnRelCompact := by intro B _ _; exact ⟨0, by simp⟩

omit [BorelSpace E] [T2Space E] [SecondCountableTopology E] in
lemma emptyPointMeasure_count (B : RelCompactBorelWindow E) :
    (emptyPointMeasure : PointMeasure E).count E B = 0 := by
  have h := PointMeasure.count_spec E (emptyPointMeasure : PointMeasure E) B
  simpa [emptyPointMeasure] using h.symm

lemma finiteSamplePointMeasure_zero (x : Fin 0 → E) :
    finiteSamplePointMeasure x = emptyPointMeasure := by
  apply pointMeasure_eq_of_toMeasure_eq
  simp [finiteSamplePointMeasure, emptyPointMeasure]

lemma finiteSampleLaw_zero (P : ProbabilityMeasure E) :
    (finiteSampleLaw P 0 : Measure (PointMeasure E)) = Measure.dirac emptyPointMeasure := by
  have he : (finiteSamplePointMeasure : (Fin 0 → E) → PointMeasure E) =
      fun _ => emptyPointMeasure := funext finiteSamplePointMeasure_zero
  simp [finiteSampleLaw, he, Measure.map_const]

lemma finitePoissonPointMeasureLaw_zero (P : ProbabilityMeasure E) :
    (finitePoissonPointMeasureLaw 0 P : Measure (PointMeasure E)) =
      Measure.dirac emptyPointMeasure := by
  change (poissonMeasure 0).bind _ = _
  rw [poissonMeasure_zero_eq_dirac, Measure.dirac_bind (measurable_of_countable _),
    finiteSampleLaw_zero]

lemma productPoissonMeasure_zero (d : ℕ) :
    productPoissonMeasure (fun _ : Fin d => 0) = Measure.dirac 0 := by
  unfold productPoissonMeasure
  simp only [poissonMeasure_zero_eq_dirac]
  apply Measure.pi_eq
  intro s hs
  by_cases h : ∀ i : Fin d, (0 : ℕ) ∈ s i
  · simp [Measure.dirac_apply', h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hnot : (0 : Fin d → ℕ) ∉ Set.univ.pi s := by simpa using h
    have hz : (Measure.dirac (0 : Fin d → ℕ)) (Set.univ.pi s) = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      simp [hnot]
    rw [hz]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Measure.dirac_apply' _ (hs i), hi]

/-- Zero intensity gives the actual Dirac law at the empty counting measure. -/
def emptyPointProcessLaw : ProbabilityMeasure (PointMeasure E) :=
  ⟨Measure.dirac emptyPointMeasure, inferInstance⟩

theorem emptyPointProcessLaw_isPoisson :
    IsPoissonPointProcessLaw E (0 : Measure E) emptyPointProcessLaw := by
  intro d B _
  have hm : Measurable (windowCountVector E B) :=
    measurable_pi_iff.mpr fun i => pointMeasure_vague_count_measurable (B i)
  have hc : windowCountVector E B emptyPointMeasure = 0 := by
    funext i
    exact emptyPointMeasure_count (B i)
  constructor
  · exact hm.aemeasurable
  · change (Measure.dirac emptyPointMeasure).map (windowCountVector E B) = _
    rw [Measure.map_dirac' hm, hc]
    change Measure.dirac 0 = productPoissonMeasure (fun _ : Fin d => 0)
    exact (productPoissonMeasure_zero d).symm

/-- Normalize a nonzero finite intensity without assuming an underlying point. -/
def normalizedFiniteIntensity (ν : Measure E) [IsFiniteMeasure ν] (hν : ν Set.univ ≠ 0) :
    ProbabilityMeasure E :=
  ⟨(ν Set.univ)⁻¹ • ν, ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hν (measure_ne_top ν Set.univ)⟩⟩

omit [TopologicalSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] in
lemma normalizedFiniteIntensity_rate (ν : Measure E) [IsFiniteMeasure ν]
    (hν : ν Set.univ ≠ 0) (B : Set E) :
    (ν Set.univ).toNNReal * ((normalizedFiniteIntensity ν hν : Measure E) B).toNNReal =
      (ν B).toNNReal := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top ν Set.univ),
    ENNReal.coe_toNNReal (measure_ne_top _ B), ENNReal.coe_toNNReal (measure_ne_top ν B)]
  change ν Set.univ * (((ν Set.univ)⁻¹ • ν) B) = _
  rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hν (measure_ne_top ν Set.univ), one_mul]


lemma map_bind_of_countable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [Countable A] [MeasurableSingletonClass A]
    (μ : Measure A) (κ : A → Measure B) (f : B → C) (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun a => (κ a).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) (measurable_of_countable _).aemeasurable,
    Measure.bind_apply hs (measurable_of_countable _).aemeasurable]
  simp_rw [Measure.map_apply hf hs]

lemma finitePoissonPointMeasureLaw_count_map (r : ℝ≥0) (P : ProbabilityMeasure E)
    {d : ℕ} (B : Fin d → RelCompactBorelWindow E) :
    (finitePoissonPointMeasureLaw r P : Measure (PointMeasure E)).map (windowCountVector E B) =
      (poissonizedCountLaw r P (windowIndicatorVector (fun i => (B i).carrier)) :
        Measure (Fin d → ℕ)) := by
  have hc : Measurable (windowCountVector E B) :=
    measurable_pi_iff.mpr fun i => pointMeasure_vague_count_measurable (B i)
  change ((poissonMeasure r).bind _).map _ = (poissonMeasure r).bind _
  rw [map_bind_of_countable _ _ _ hc]
  congr 1
  funext n
  change ((Measure.pi (fun _ : Fin n => (P : Measure E))).map finiteSamplePointMeasure).map _ =
    (Measure.pi (fun _ : Fin n => (P : Measure E))).map _
  rw [Measure.map_map hc (finiteSamplePointMeasure_continuous n).measurable]
  congr 1
  funext x i
  simp only [Function.comp_def, windowCountVector, finiteSamplePointMeasure_count,
    Finset.sum_apply, windowIndicatorVector]

/-- An explicit finite-intensity Poisson point-process law. -/
def finiteIntensityPoissonLaw (ν : Measure E) [IsFiniteMeasure ν] :
    ProbabilityMeasure (PointMeasure E) :=
  if hν : ν Set.univ = 0 then emptyPointProcessLaw
  else finitePoissonPointMeasureLaw (ν Set.univ).toNNReal (normalizedFiniteIntensity ν hν)

/-- The actual iid-sample construction has independent Poisson counts on
all finite disjoint families of relatively compact Borel windows. -/
theorem finiteIntensityPoissonLaw_isPoisson (ν : Measure E) [IsFiniteMeasure ν] :
    IsPoissonPointProcessLaw E ν (finiteIntensityPoissonLaw ν) := by
  by_cases hν : ν Set.univ = 0
  · have hz : ν = 0 := Measure.measure_univ_eq_zero.mp hν
    subst ν
    simpa [finiteIntensityPoissonLaw] using (emptyPointProcessLaw_isPoisson (E := E))
  · simp only [finiteIntensityPoissonLaw, dite_eq_right hν]
    intro d B hB
    have hc : Measurable (windowCountVector E B) :=
      measurable_pi_iff.mpr fun i => pointMeasure_vague_count_measurable (B i)
    constructor
    · exact hc.aemeasurable
    · rw [finitePoissonPointMeasureLaw_count_map,
        poissonizedCountLaw_disjoint_windows _ _ _ (fun i => (B i).measurableSet) hB]
      congr 1
      funext i
      exact normalizedFiniteIntensity_rate ν hν (B i).carrier

end WP.Probability

