import Papers.WP.Proof.Probability.MarkedFirstSelector

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped ENNReal NNReal Classical

/-- Uniqueness is a property of the actual atom with multiplicity one; every
valid tie-selecting first-state map therefore agrees there. -/
theorem isFirstMarkedPoint_eq_of_unique (ξ : PointMeasure MarkedLengthSpace)
    (p q : MarkedFirstState) (hp : IsUniqueFirstMarkedPoint ξ p)
    (hq : IsFirstMarkedPoint ξ q) : p = q := by
  have ht : p.1 = q.1 := (markedFirstTime_eq_of_isFirst ξ p hp.2.1).symm.trans
    (markedFirstTime_eq_of_isFirst ξ q hq)
  have hqn : q.1 ≠ ∞ := ht ▸ hp.1
  have hpa : ξ.toMeasure {(p.1.toNNReal, p.2)} ≠ 0 := by
    have h := hp.2.1
    simp only [IsFirstMarkedPoint, hp.1, ite_false] at h
    exact h.1
  have hqa : ξ.toMeasure {(q.1.toNNReal, q.2)} ≠ 0 := by
    simp only [IsFirstMarkedPoint, hqn, ite_false] at hq
    exact hq.1
  apply Prod.ext ht
  by_contra hmark
  let A : Set MarkedLengthSpace := {(p.1.toNNReal, p.2)}
  let B : Set MarkedLengthSpace := {p.1.toNNReal} ×ˢ (univ : Set ℕ)
  have hAB : A ⊆ B := by simp [A, B, singleton_subset_iff]
  have hzero : ξ.toMeasure (B \ A) = 0 := by
    rw [measure_sdiff hAB (measurableSet_singleton _).nullMeasurableSet]
    · apply tsub_eq_zero_of_le
      exact hp.2.2 ▸ pointMeasure_one_le_singleton ξ hpa
    · exact (lt_of_le_of_lt (measure_mono hAB) (hp.2.2 ▸ ENNReal.one_lt_top)).ne
  apply hqa
  apply measure_mono_null _ hzero
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact ⟨by simp [B, ht], by simpa [A, ht] using Ne.symm hmark⟩

def markedFirstValue (f : MarkedLengthSpace → ℝ≥0∞)
    (ξ : PointMeasure MarkedLengthSpace) : ℝ≥0∞ :=
  if (markedFirstSelector ξ).1 = ∞ then 0
    else f ((markedFirstSelector ξ).1.toNNReal, (markedFirstSelector ξ).2)

theorem measurable_markedFirstValue {f : MarkedLengthSpace → ℝ≥0∞} (hf : Measurable f) :
    Measurable (markedFirstValue f) :=
  Measurable.ite (measurableSet_eq_fun measurable_markedFirstSelector.fst measurable_const)
    measurable_const (hf.comp (measurable_markedFirstSelector.fst.ennreal_toNNReal.prodMk
      measurable_markedFirstSelector.snd))

theorem markedFirstValue_eq_of_unique (f : MarkedLengthSpace → ℝ≥0∞)
    (ξ : PointMeasure MarkedLengthSpace) (hξ : MarkedTimePrefixFinite ξ)
    (p : MarkedLengthSpace) (hp : IsUniqueFirstMarkedPoint ξ (markedFirstEmbed p)) :
    markedFirstValue f ξ = f p := by
  have he := isFirstMarkedPoint_eq_of_unique ξ (markedFirstEmbed p) (markedFirstSelector ξ)
    hp (markedFirstSelector_isFirst ξ hξ)
  simp only [markedFirstValue, ← he, markedFirstEmbed, ENNReal.coe_ne_top, ite_false,
    ENNReal.toNNReal_coe, Prod.mk.eta]

end WP.Probability
