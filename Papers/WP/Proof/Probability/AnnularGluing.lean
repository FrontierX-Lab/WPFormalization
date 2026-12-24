import Papers.WP.Proof.Probability.FinitePoissonPointMeasure
import Papers.WP.Proof.Probability.PointMeasureTopology
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology CompactlySupported ENNReal NNReal Classical

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- The disjoint layers of a compact exhaustion, including its first compact. -/
def exhaustionLayer (K : CompactExhaustion E) (n : ℕ) : Set E :=
  K.shiftr (n + 1) \ K.shiftr n

omit [MeasurableSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] in
lemma mem_exhaustionLayer_iff (K : CompactExhaustion E) (n : ℕ) (x : E) :
    x ∈ exhaustionLayer K n ↔ K.find x = n := by
  simp only [exhaustionLayer, Set.mem_sdiff, K.shiftr.mem_iff_find_le,
    CompactExhaustion.find_shiftr]
  omega

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma exhaustionLayer_measurable (K : CompactExhaustion E) (n : ℕ) :
    MeasurableSet (exhaustionLayer K n) :=
  (K.shiftr.isCompact (n + 1)).isClosed.measurableSet.diff
    (K.shiftr.isCompact n).isClosed.measurableSet

omit [MeasurableSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] in
lemma exhaustionLayer_subset (K : CompactExhaustion E) (n : ℕ) :
    exhaustionLayer K n ⊆ K n := by
  intro x hx
  exact K.mem_iff_find_le.mpr (mem_exhaustionLayer_iff K n x |>.mp hx |>.le)

omit [MeasurableSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] in
lemma exhaustionLayer_disjoint (K : CompactExhaustion E) :
    Pairwise (fun n m => Disjoint (exhaustionLayer K n) (exhaustionLayer K m)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hn hm
  exact hnm ((mem_exhaustionLayer_iff K n x).mp hn |>.symm.trans
    ((mem_exhaustionLayer_iff K m x).mp hm))

omit [MeasurableSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E]
  [SecondCountableTopology E] in
lemma iUnion_exhaustionLayer (K : CompactExhaustion E) :
    (⋃ n, exhaustionLayer K n) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨K.find x, (mem_exhaustionLayer_iff K (K.find x) x).mpr rfl⟩

/-- Actual point measures supported on one layer. -/
abbrev AnnularPointMeasure (K : CompactExhaustion E) (n : ℕ) :=
  {ξ : PointMeasure E // ξ.toMeasure (exhaustionLayer K n)ᶜ = 0}

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma annular_component_eq_zero (K : CompactExhaustion E)
    (ξ : (n : ℕ) → AnnularPointMeasure K n) {B : Set E} {N n : ℕ}
    (hB : B ⊆ K N) (hn : N < n) : (ξ n).val.toMeasure B = 0 := by
  apply measure_mono_null _ (ξ n).property
  intro x hx hxn
  have hfind := K.mem_iff_find_le.mp (hB hx)
  have heq := (mem_exhaustionLayer_iff K n x).mp hxn
  omega

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma annular_sum_apply (K : CompactExhaustion E)
    (ξ : (n : ℕ) → AnnularPointMeasure K n) {B : Set E} {N : ℕ}
    (hB : B ⊆ K N) :
    (Measure.sum (fun n => (ξ n).val.toMeasure)) B =
      ∑ n ∈ Finset.range (N + 1), (ξ n).val.toMeasure B := by
  rw [Measure.sum_apply_of_countable]
  apply tsum_eq_sum
  intro n hn
  exact annular_component_eq_zero K ξ hB (by simpa using hn)

lemma annular_sum_locallyFinite (K : CompactExhaustion E)
    (ξ : (n : ℕ) → AnnularPointMeasure K n) :
    IsLocallyFiniteMeasure (Measure.sum (fun n => (ξ n).val.toMeasure)) := by
  constructor
  intro x
  obtain ⟨N, hN⟩ := K.exists_mem_nhds x
  refine ⟨K N, hN, ?_⟩
  rw [annular_sum_apply K ξ (Subset.rfl : K N ⊆ K N)]
  exact ENNReal.sum_lt_top.mpr fun n _ => (K.isCompact N).measure_lt_top

/-- The locally finite sum of a deterministic sequence of annular configurations. -/
def annularPointMeasureSum (K : CompactExhaustion E)
    (ξ : (n : ℕ) → AnnularPointMeasure K n) : PointMeasure E where
  toMeasure := Measure.sum (fun n => (ξ n).val.toMeasure)
  locallyFinite := annular_sum_locallyFinite K ξ
  regular := by
    have := annular_sum_locallyFinite K ξ
    infer_instance
  integerOnRelCompact := by
    intro B hB hK
    obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hK
    let W : RelCompactBorelWindow E := ⟨B, hB, hK⟩
    refine ⟨∑ n ∈ Finset.range (N + 1), (ξ n).val.count E W, ?_⟩
    rw [annular_sum_apply K ξ (subset_closure.trans hN), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact PointMeasure.count_spec E (ξ n).val W

lemma annularPointMeasureSum_count (K : CompactExhaustion E)
    (ξ : (n : ℕ) → AnnularPointMeasure K n) (B : RelCompactBorelWindow E)
    {N : ℕ} (hB : B.carrier ⊆ K N) :
    (annularPointMeasureSum K ξ).count E B =
      ∑ n ∈ Finset.range (N + 1), (ξ n).val.count E B := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec]
  change (Measure.sum (fun n => (ξ n).val.toMeasure)) B.carrier = _
  rw [annular_sum_apply K ξ hB, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ => PointMeasure.count_spec E (ξ n).val B


lemma annularPointMeasureSum_integral (K : CompactExhaustion E)
    (ξ : (n : ℕ) → AnnularPointMeasure K n) (f : C_c(E, ℝ))
    {N : ℕ} (hf : tsupport f ⊆ K N) :
    (∫ x, f x ∂(annularPointMeasureSum K ξ).toMeasure) =
      ∑ n ∈ Finset.range (N + 1), ∫ x, f x ∂(ξ n).val.toMeasure := by
  have hi : Integrable f (annularPointMeasureSum K ξ).toMeasure := f.integrable
  rw [annularPointMeasureSum, integral_sum_measure hi]
  apply tsum_eq_sum
  intro n hn
  have hzero : (ξ n).val.toMeasure (Function.support f) = 0 :=
    annular_component_eq_zero K ξ (subset_tsupport f |>.trans hf) (by simpa using hn)
  apply integral_eq_zero_of_ae
  exact ae_iff.mpr hzero

/-- Compact test functions see only finitely many layers, so deterministic
annular summation is continuous for the original vague topology. -/
theorem annularPointMeasureSum_continuous (K : CompactExhaustion E) :
    Continuous (annularPointMeasureSum K) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  have he : (fun ξ : (n : ℕ) → AnnularPointMeasure K n =>
      ∫ x, f x ∂(annularPointMeasureSum K ξ).toMeasure) =
      fun ξ => ∑ n ∈ Finset.range (N + 1), ∫ x, f x ∂(ξ n).val.toMeasure :=
    funext fun ξ => annularPointMeasureSum_integral K ξ f hN
  change Continuous (fun ξ => ∫ x, f x ∂(annularPointMeasureSum K ξ).toMeasure)
  rw [he]
  apply continuous_finsetSum
  intro n _
  have hc : Continuous (fun η : PointMeasure E => fun g : C_c(E, ℝ) =>
      ∫ x, g x ∂η.toMeasure) := continuous_induced_dom
  exact ((continuous_apply f).comp hc).comp (continuous_subtype_val.comp (continuous_apply n))

theorem annularPointMeasureSum_measurable (K : CompactExhaustion E) :
    Measurable (annularPointMeasureSum K) := by
  let : SecondCountableTopology (PointMeasure E) :=
    (pointMeasure_vague_metrizable_secondCountable E).2
  let (n : ℕ) : SecondCountableTopology (AnnularPointMeasure K n) :=
    TopologicalSpace.Subtype.secondCountableTopology {ξ : PointMeasure E | ξ.toMeasure (exhaustionLayer K n)ᶜ = 0}
  let (n : ℕ) : OpensMeasurableSpace (AnnularPointMeasure K n) := inferInstance
  exact (annularPointMeasureSum_continuous K).measurable

end WP.Probability
