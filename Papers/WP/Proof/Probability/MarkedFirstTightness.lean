import Papers.WP.Proof.Probability.MarkedFirstCompactProjection
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped _root_.Topology ENNReal NNReal Classical

def markedPrefixOpen (n : ℕ) : Set MarkedLengthSpace := Iio (n : ℝ≥0) ×ˢ Iio n

theorem isOpen_markedPrefixOpen (n : ℕ) : IsOpen (markedPrefixOpen n) :=
  isOpen_Iio.prod (isOpen_discrete _)

theorem monotone_markedPrefixOpen : Monotone markedPrefixOpen := by
  intro i j hij
  exact Set.prod_mono (Iio_subset_Iio (Nat.cast_le.mpr hij)) (Iio_subset_Iio hij)

theorem iUnion_markedPrefixOpen : (⋃ n : ℕ, markedPrefixOpen n) = univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 (p.2 : ℝ≥0))
  apply mem_iUnion.mpr
  refine ⟨n, (le_max_left _ _).trans_lt hn, ?_⟩
  exact_mod_cast (le_max_right p.1 (p.2 : ℝ≥0)).trans_lt hn

theorem exists_markedPrefixOpen_void_lt
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)), ξ.toMeasure ≠ 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, (Q : Measure (PointMeasure MarkedLengthSpace))
      {ξ | ξ.toMeasure (markedPrefixOpen n) = 0} < ε := by
  let A (n : ℕ) : Set (PointMeasure MarkedLengthSpace) :=
    {ξ | ξ.toMeasure (markedPrefixOpen n) = 0}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (isClosed_pointMeasure_open_void (isOpen_markedPrefixOpen n)).measurableSet
  have ha : Antitone A := by
    intro i j hij ξ hξ
    exact measure_mono_null (monotone_markedPrefixOpen hij) hξ
  have hcap : (⋂ n, A n) = {ξ : PointMeasure MarkedLengthSpace | ξ.toMeasure = 0} := by
    ext ξ
    simp only [mem_iInter, A, mem_ofPred_eq]
    constructor
    · intro h
      apply Measure.measure_univ_eq_zero.mp
      rw [← iUnion_markedPrefixOpen, Monotone.measure_iUnion monotone_markedPrefixOpen]
      simp [h]
    · intro h n
      simp [h]
  have hz : (Q : Measure (PointMeasure MarkedLengthSpace)) (⋂ n, A n) = 0 := by
    rw [hcap]
    simpa only [ae_iff, not_not] using hQ
  have hlim := tendsto_measure_iInter_atTop (μ := (Q : Measure (PointMeasure MarkedLengthSpace)))
    (fun n => (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at hlim
  exact (hlim.eventually (gt_mem_nhds hε)).exists

theorem firstState_outside_compact_subset
    {Ω : Type*} (Ξ : Ω → PointMeasure MarkedLengthSpace) (S : Ω → MarkedFirstState)
    (N K : ℕ) :
    {ω | S ω ∉ markedFirstStateCompact (N : ℝ≥0) K} ⊆
      {ω | ¬IsFirstMarkedPoint (Ξ ω) (S ω)} ∪
      {ω | (Ξ ω).toMeasure (markedPrefixOpen N) = 0} ∪
      {ω | (Ξ ω).toMeasure (Iic (N : ℝ≥0) ×ˢ {k : ℕ | K ≤ k}) ≠ 0} := by
  intro ω hout
  by_cases hvalid : IsFirstMarkedPoint (Ξ ω) (S ω)
  swap
  · exact Or.inl (Or.inl hvalid)
  by_cases ht : (S ω).1 ≤ (N : ℝ≥0∞)
  · right
    have hk : K ≤ (S ω).2 := by
      by_contra hn
      exact hout ((mem_markedFirstStateCompact_iff _ _ _).mpr ⟨ht, lt_of_not_ge hn⟩)
    have htop : (S ω).1 ≠ ∞ := (ht.trans_lt ENNReal.coe_lt_top).ne
    have hgood := hvalid
    simp only [IsFirstMarkedPoint, htop, ite_false] at hgood
    intro hz
    apply hgood.1
    apply measure_mono_null _ hz
    apply singleton_subset_iff.mpr
    refine ⟨?_, hk⟩
    exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal htop) ▸ ht)
  · left; right
    have hz := (isFirstMarkedPoint_gt_iff_void (Ξ ω) (S ω) hvalid (N : ℝ≥0)).mp
      (lt_of_not_ge ht)
    apply measure_mono_null _ hz
    exact Set.prod_mono Iio_subset_Iic_self (subset_univ _)

theorem markedLaw_eventually_closed_lt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Ξ : (n : ℕ) → Ω n → PointMeasure MarkedLengthSpace)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hΞ : ∀ n, AEMeasurable (Ξ n) (μ n)) (hLaw : LawConverges μ Ξ Q id)
    {C : Set (PointMeasure MarkedLengthSpace)} (hC : IsClosed C)
    {ε : ℝ≥0∞} (hε : (Q : Measure (PointMeasure MarkedLengthSpace)) C < ε) :
    ∀ᶠ n in atTop, (μ n) {ω | Ξ n ω ∈ C} < ε := by
  let : MetrizableSpace (PointMeasure MarkedLengthSpace) :=
    (pointMeasure_vague_metrizable_secondCountable MarkedLengthSpace).1
  have hd := (lawConverges_iff_tendstoInDistribution μ Ξ
    (Q : Measure (PointMeasure MarkedLengthSpace)) id hΞ aemeasurable_id).mp hLaw
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto hC
  change limsup (fun n => ((μ n).map (Ξ n)) C) atTop ≤
    ((Q : Measure (PointMeasure MarkedLengthSpace)).map id) C at hl
  rw [Measure.map_id] at hl
  simp_rw [Measure.map_apply_of_aemeasurable (hΞ _) hC.measurableSet] at hl
  exact eventually_lt_of_limsup_lt (hl.trans_lt hε)

/-- Vague convergence to a nonempty process controls the first-time tail;
the original high-mark no-escape condition controls its mark tail. Invalid
selections contribute only their given vanishing probability. -/
theorem markedFirst_asymptotically_compact_tight
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Ξ : (n : ℕ) → Ω n → PointMeasure MarkedLengthSpace)
    (S : (n : ℕ) → Ω n → MarkedFirstState)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hΞ : ∀ n, AEMeasurable (Ξ n) (μ n))
    (hQ : ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)), ξ.toMeasure ≠ 0)
    (hbad : Tendsto (fun n => (μ n) {ω | ¬IsFirstMarkedPoint (Ξ n ω) (S n ω)}) atTop (𝓝 0))
    (hescape : MarkedNoEscape μ Ξ) (hLaw : LawConverges μ Ξ Q id) :
    ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ᶠ n in atTop,
      (μ n) {ω | S n ω ∉ markedFirstStateCompact (j : ℝ≥0) j} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hδ : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N, hN⟩ := exists_markedPrefixOpen_void_lt Q hQ (ENNReal.ofReal_pos.mpr hδ)
  have hvoid := markedLaw_eventually_closed_lt μ Ξ Q hΞ hLaw
    (isClosed_pointMeasure_open_void (isOpen_markedPrefixOpen N)) hN
  obtain ⟨K, hK⟩ := hescape (N : ℝ≥0) (ε / 3) hδ
  have hb := hbad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  refine ⟨max N K, ?_⟩
  filter_upwards [hvoid, hK, hb] with n hnVoid hnTail hnBad
  calc
    _ ≤ (μ n) {ω | S n ω ∉ markedFirstStateCompact (N : ℝ≥0) K} := by
      apply measure_mono
      intro ω hω hmem
      exact hω (markedFirstStateCompact_mono (Nat.cast_le.mpr (le_max_left _ _))
        (le_max_right _ _) hmem)
    _ ≤ (μ n) {ω | ¬IsFirstMarkedPoint (Ξ n ω) (S n ω)} +
        (μ n) {ω | (Ξ n ω).toMeasure (markedPrefixOpen N) = 0} +
        (μ n) {ω | (Ξ n ω).toMeasure (Iic (N : ℝ≥0) ×ˢ {k : ℕ | K ≤ k}) ≠ 0} := by
      apply (measure_mono (firstState_outside_compact_subset (Ξ n) (S n) N K)).trans
      exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      add_le_add (add_le_add hnBad.le hnVoid.le) hnTail
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le,
        ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) hδ.le]
      congr 1
      ring

end WP.Probability
