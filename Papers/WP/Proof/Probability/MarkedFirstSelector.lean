import Papers.WP.Proof.Probability.PointMeasureAtoms
import Papers.WP.Proof.Probability.MarkedFirstPointVoids
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! A genuine measurable first-point selector, constructed from rational
prefix evaluations. It is valid whenever all-mark time prefixes are finite. -/
noncomputable section
namespace WP.Probability

open MeasureTheory Set Filter
open scoped _root_.Topology ENNReal NNReal Classical

/-- Restriction to an arbitrary set of discrete marks, on the actual carrier. -/
def markedRestrictMarks (ξ : PointMeasure MarkedLengthSpace) (S : Set ℕ) :
    PointMeasure MarkedLengthSpace where
  toMeasure := ξ.toMeasure.restrict (univ ×ˢ S)
  locallyFinite := inferInstance
  regular := inferInstance
  integerOnRelCompact := by
    intro B hB hBc
    rw [Measure.restrict_apply hB]
    exact ξ.integerOnRelCompact _ (hB.inter (MeasurableSet.univ.prod (Set.to_countable S).measurableSet))
      (hBc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left))

@[simp] theorem markedRestrictMarks_prefix (ξ : PointMeasure MarkedLengthSpace)
    (S : Set ℕ) (t : ℝ≥0) :
    (markedRestrictMarks ξ S).toMeasure (Iic t ×ˢ (univ : Set ℕ)) =
      ξ.toMeasure (Iic t ×ˢ S) := by
  rw [markedRestrictMarks, Measure.restrict_apply (measurableSet_Iic.prod MeasurableSet.univ)]
  simp only [prod_inter_prod, inter_univ, univ_inter]

theorem markedRestrictMarks_prefixFinite (ξ : PointMeasure MarkedLengthSpace)
    (S : Set ℕ) (hξ : MarkedTimePrefixFinite ξ) :
    MarkedTimePrefixFinite (markedRestrictMarks ξ S) := by
  intro t
  rw [markedRestrictMarks_prefix]
  exact (measure_mono (prod_mono_right (subset_univ _))).trans_lt (hξ t)

/-- The first time visible in the mark set, or infinity when all rational
prefixes are void. The infimum is countable and hence measurable. -/
def markedFirstTimeIn (S : Set ℕ) (ξ : PointMeasure MarkedLengthSpace) : ℝ≥0∞ :=
  ⨅ q : ℚ, if ξ.toMeasure (Iic (Real.toNNReal q) ×ˢ S) = 0 then ∞
    else (Real.toNNReal q : ℝ≥0∞)

def markedFirstTime (ξ : PointMeasure MarkedLengthSpace) : ℝ≥0∞ :=
  markedFirstTimeIn univ ξ

theorem measurable_markedFirstTimeIn (S : Set ℕ) : Measurable (markedFirstTimeIn S) := by
  apply Measurable.iInf
  intro q
  exact Measurable.ite
    ((pointMeasure_borel_eval_measurable
      (measurableSet_Iic.prod (Set.to_countable S).measurableSet)) (measurableSet_singleton 0))
    measurable_const measurable_const

theorem measurable_markedFirstTime : Measurable markedFirstTime :=
  measurable_markedFirstTimeIn univ

@[simp] theorem markedFirstTime_restrict (ξ : PointMeasure MarkedLengthSpace) (S : Set ℕ) :
    markedFirstTime (markedRestrictMarks ξ S) = markedFirstTimeIn S ξ := by
  simp only [markedFirstTime, markedFirstTimeIn, markedRestrictMarks_prefix]

/-- The countable-prefix definition recovers every actual first time exactly. -/
theorem markedFirstTime_eq_of_isFirst (ξ : PointMeasure MarkedLengthSpace)
    (p : MarkedFirstState) (hp : IsFirstMarkedPoint ξ p) : markedFirstTime ξ = p.1 := by
  have hvoid := isFirstMarkedPoint_gt_iff_void ξ p hp
  apply le_antisymm
  · by_contra hle
    obtain ⟨q, _, hpq, hqt⟩ := ENNReal.lt_iff_exists_rat_btwn.mp (lt_of_not_ge hle)
    have hn : ξ.toMeasure (Iic (Real.toNNReal q) ×ˢ (univ : Set ℕ)) ≠ 0 := by
      intro hz
      exact (not_lt_of_ge hpq.le) ((hvoid _).mpr hz)
    have hleq : markedFirstTime ξ ≤ (Real.toNNReal q : ℝ≥0∞) := by
      exact (iInf_le _ q).trans_eq (ite_eq_right hn)
    exact (not_lt_of_ge hleq) hqt
  · apply le_iInf
    intro q
    split_ifs with hq
    · exact le_top
    · exact le_of_not_gt (fun h => hq ((hvoid _).mp h))

@[simp] theorem markedFirstTime_eq_top_of_zero (ξ : PointMeasure MarkedLengthSpace)
    (hξ : ξ.toMeasure = 0) : markedFirstTime ξ = ∞ := by
  apply markedFirstTime_eq_of_isFirst ξ (∞, 0)
  exact (isFirstMarkedPoint_top ξ 0).mpr hξ

theorem markedFirstTime_ne_top_of_prefixFinite (ξ : PointMeasure MarkedLengthSpace)
    (hprefix : MarkedTimePrefixFinite ξ) (hne : ξ.toMeasure ≠ 0) :
    markedFirstTime ξ ≠ ∞ := by
  obtain ⟨p, hp⟩ := exists_firstMarkedPoint_of_prefixFinite ξ hprefix hne
  rw [markedFirstTime_eq_of_isFirst ξ (markedFirstEmbed p) hp]
  exact ENNReal.coe_ne_top

/-- An actual first atom remains first after restricting to its own mark. -/
theorem isFirstMarkedPoint_restrict_own_mark (ξ : PointMeasure MarkedLengthSpace)
    (p : MarkedLengthSpace) (hp : IsFirstMarkedPoint ξ (markedFirstEmbed p)) :
    IsFirstMarkedPoint (markedRestrictMarks ξ {p.2}) (markedFirstEmbed p) := by
  obtain ⟨ha, hz⟩ := (isFirstMarkedPoint_embed ξ p).mp hp
  apply (isFirstMarkedPoint_embed _ p).mpr
  constructor
  · change ξ.toMeasure.restrict (univ ×ˢ {p.2}) {p} ≠ 0
    rw [Measure.restrict_apply (measurableSet_singleton p), inter_eq_left.mpr]
    · exact ha
    · intro x hx
      rcases mem_singleton_iff.mp hx with rfl
      exact ⟨mem_univ _, mem_singleton _⟩
  · change ξ.toMeasure.restrict (univ ×ˢ {p.2}) (Iio p.1 ×ˢ (univ : Set ℕ)) = 0
    rw [Measure.restrict_apply (measurableSet_Iio.prod MeasurableSet.univ)]
    exact measure_mono_null
      (show (Iio p.1 ×ˢ (univ : Set ℕ)) ∩ (univ ×ˢ {p.2}) ⊆ Iio p.1 ×ˢ univ from inter_subset_left) hz

@[simp] theorem markedRestrictMarks_singleton (ξ : PointMeasure MarkedLengthSpace)
    (S : Set ℕ) (p : MarkedLengthSpace) :
    (markedRestrictMarks ξ S).toMeasure {p} =
      if p.2 ∈ S then ξ.toMeasure {p} else 0 := by
  rw [markedRestrictMarks, Measure.restrict_apply (measurableSet_singleton p)]
  by_cases hp : p.2 ∈ S
  · rw [ite_eq_left hp, inter_eq_left.mpr]
    exact singleton_subset_iff.mpr ⟨mem_univ _, hp⟩
  · rw [ite_eq_right hp, Set.disjoint_iff_inter_eq_empty.mp]
    · exact measure_empty
    · exact Set.disjoint_singleton_left.mpr (by simpa using hp)

def markedFirstMarkCandidate (ξ : PointMeasure MarkedLengthSpace) (k : ℕ) : Prop :=
  markedFirstTimeIn {k} ξ = markedFirstTime ξ

theorem measurableSet_markedFirstMarkCandidate (k : ℕ) :
    MeasurableSet {ξ | markedFirstMarkCandidate ξ k} :=
  measurableSet_eq_fun (measurable_markedFirstTimeIn {k}) measurable_markedFirstTime

private theorem markedFirstMarkWitness (ξ : PointMeasure MarkedLengthSpace) :
    ∃ k, markedFirstMarkCandidate ξ k ∨ ¬∃ j, markedFirstMarkCandidate ξ j := by
  by_cases h : ∃ k, markedFirstMarkCandidate ξ k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr h⟩

def markedFirstMark (ξ : PointMeasure MarkedLengthSpace) : ℕ :=
  Nat.find (markedFirstMarkWitness ξ)

theorem measurable_markedFirstMark : Measurable markedFirstMark := by
  classical
  unfold markedFirstMark
  apply measurable_find markedFirstMarkWitness
  intro k
  have hex : MeasurableSet {ξ | ∃ j, markedFirstMarkCandidate ξ j} := by
    simpa only [ofPred_exists] using
      MeasurableSet.iUnion (fun j => measurableSet_markedFirstMarkCandidate j)
  exact (measurableSet_markedFirstMarkCandidate k).union hex.compl

theorem markedFirstMark_spec (ξ : PointMeasure MarkedLengthSpace)
    (h : ∃ k, markedFirstMarkCandidate ξ k) :
    markedFirstMarkCandidate ξ (markedFirstMark ξ) := by
  exact (Nat.find_spec (markedFirstMarkWitness ξ)).resolve_right (not_not.mpr h)

/-- A measurable actual first-state map. For malformed infinite-mark inputs its
value is only a convention; validity is proved under whole-prefix finiteness. -/
def markedFirstSelector (ξ : PointMeasure MarkedLengthSpace) : MarkedFirstState :=
  (markedFirstTime ξ, markedFirstMark ξ)

theorem measurable_markedFirstSelector : Measurable markedFirstSelector :=
  measurable_markedFirstTime.prodMk measurable_markedFirstMark

/-- The selector picks an actual earliest atom, allowing arbitrary multiplicity
or tied marks, on every marked point measure with finite time prefixes. -/
theorem markedFirstSelector_isFirst (ξ : PointMeasure MarkedLengthSpace)
    (hprefix : MarkedTimePrefixFinite ξ) : IsFirstMarkedPoint ξ (markedFirstSelector ξ) := by
  by_cases hz : ξ.toMeasure = 0
  · change IsFirstMarkedPoint ξ (markedFirstTime ξ, markedFirstMark ξ)
    rw [markedFirstTime_eq_top_of_zero ξ hz]
    exact (isFirstMarkedPoint_top ξ _).mpr hz
  obtain ⟨p, hp⟩ := exists_firstMarkedPoint_of_prefixFinite ξ hprefix hz
  have ht : markedFirstTime ξ = (p.1 : ℝ≥0∞) := markedFirstTime_eq_of_isFirst ξ _ hp
  have hc : markedFirstMarkCandidate ξ p.2 := by
    change markedFirstTimeIn {p.2} ξ = markedFirstTime ξ
    rw [← markedFirstTime_restrict, ht]
    exact markedFirstTime_eq_of_isFirst _ _ (isFirstMarkedPoint_restrict_own_mark ξ p hp)
  let k := markedFirstMark ξ
  have hk : markedFirstTime (markedRestrictMarks ξ {k}) = markedFirstTime ξ := by
    rw [markedFirstTime_restrict]
    exact markedFirstMark_spec ξ ⟨p.2, hc⟩
  have hn : (markedRestrictMarks ξ {k}).toMeasure ≠ 0 := by
    intro hn
    have htop := markedFirstTime_eq_top_of_zero _ hn
    rw [hk, ht] at htop
    exact ENNReal.coe_ne_top htop
  obtain ⟨q, hq⟩ := exists_firstMarkedPoint_of_prefixFinite (markedRestrictMarks ξ {k})
    (markedRestrictMarks_prefixFinite ξ {k} hprefix) hn
  have hqt : markedFirstTime ξ = (q.1 : ℝ≥0∞) :=
    hk.symm.trans (markedFirstTime_eq_of_isFirst _ _ hq)
  have hqatom := ((isFirstMarkedPoint_embed _ q).mp hq).1
  have hqk : q.2 = k := by
    by_contra hne
    simp only [markedRestrictMarks_singleton, mem_singleton_iff, hne, ite_false] at hqatom
    exact hqatom rfl
  have ha : ξ.toMeasure {q} ≠ 0 := by
    simpa only [markedRestrictMarks_singleton, mem_singleton_iff, hqk, ite_true] using hqatom
  have he : markedFirstSelector ξ = markedFirstEmbed q :=
    Prod.ext hqt hqk.symm
  rw [he]
  apply (isFirstMarkedPoint_embed ξ q).mpr
  refine ⟨ha, ?_⟩
  have htime : q.1 = p.1 := ENNReal.coe_injective (hqt.symm.trans ht)
  rw [htime]
  exact ((isFirstMarkedPoint_embed ξ p).mp hp).2

end WP.Probability
