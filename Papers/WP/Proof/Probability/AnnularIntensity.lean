import Papers.WP.Proof.Probability.AnnularGluing

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

instance annularIntensity_finite (K : CompactExhaustion E) (ν : Measure E)
    [IsLocallyFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (ν.restrict (exhaustionLayer K n)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (exhaustionLayer_subset K n)).trans_lt (K.isCompact n).measure_lt_top

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma annularIntensity_compl (K : CompactExhaustion E) (ν : Measure E) (n : ℕ) :
    (ν.restrict (exhaustionLayer K n)) (exhaustionLayer K n)ᶜ = 0 := by
  rw [Measure.restrict_apply (exhaustionLayer_measurable K n).compl]
  simp

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma sum_annularIntensity (K : CompactExhaustion E) (ν : Measure E) :
    Measure.sum (fun n => ν.restrict (exhaustionLayer K n)) = ν := by
  rw [← Measure.restrict_iUnion (exhaustionLayer_disjoint K) (exhaustionLayer_measurable K),
    iUnion_exhaustionLayer, Measure.restrict_univ]

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
lemma annularIntensity_late_apply (K : CompactExhaustion E) (ν : Measure E)
    {B : Set E} (hBmeas : MeasurableSet B) {N n : ℕ} (hB : B ⊆ K N) (hn : N < n) :
    (ν.restrict (exhaustionLayer K n)) B = 0 := by
  rw [Measure.restrict_apply hBmeas]
  have hd : Disjoint B (exhaustionLayer K n) := by
    apply Set.disjoint_left.mpr
    intro x hx hlayer
    have hfind := K.mem_iff_find_le.mp (hB hx)
    have heq := (mem_exhaustionLayer_iff K n x).mp hlayer
    omega
  rw [hd.inter_eq]
  simp

lemma annularIntensity_apply_sum (K : CompactExhaustion E) (ν : Measure E)
    {B : Set E} (hBmeas : MeasurableSet B) {N : ℕ} (hB : B ⊆ K N) :
    (∑ n : Fin (N + 1), (ν.restrict (exhaustionLayer K n.val)) B) = ν B := by
  conv_rhs => rw [← sum_annularIntensity K ν, Measure.sum_apply _ hBmeas]
  rw [Fin.sum_univ_eq_sum_range (fun n => (ν.restrict (exhaustionLayer K n)) B) (N + 1)]
  symm
  apply tsum_eq_sum
  intro n hn
  exact annularIntensity_late_apply K ν hBmeas hB (by simpa using hn)

lemma annularIntensity_windowRates_sum (K : CompactExhaustion E) (ν : Measure E)
    [IsLocallyFiniteMeasure ν] {d N : ℕ} (B : Fin d → RelCompactBorelWindow E)
    (hB : ∀ i, (B i).carrier ⊆ K N) :
    (fun i => ∑ n : Fin (N + 1), windowRates E (ν.restrict (exhaustionLayer K n.val)) B i) =
      windowRates E ν B := by
  funext i
  apply ENNReal.coe_injective
  rw [ENNReal.ofNNReal_finsetSum]
  simp_rw [windowRates_coe]
  exact annularIntensity_apply_sum K ν (B i).measurableSet (hB i)

end WP.Probability
