import Papers.WP.Proof.Probability.MarkedFirstUniqueness
import Papers.WP.Proof.Probability.PointMeasureRestriction

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped ENNReal NNReal Classical

theorem pointMeasureRestrict_prefixFinite (ξ : PointMeasure MarkedLengthSpace)
    (hξ : MarkedTimePrefixFinite ξ) (A : Set MarkedLengthSpace) (hA : MeasurableSet A) :
    MarkedTimePrefixFinite (pointMeasureRestrict A hA ξ) := by
  intro T
  exact (Measure.restrict_le_self _).trans_lt (hξ T)

theorem markedFirstValue_of_zero (f : MarkedLengthSpace → ℝ≥0∞)
    (ξ : PointMeasure MarkedLengthSpace) (hξ : ξ.toMeasure = 0) :
    markedFirstValue f ξ = 0 := by
  simp only [markedFirstValue, markedFirstSelector, markedFirstTime_eq_top_of_zero ξ hξ, ite_true]

/-- Restricting before a unique first atom yields the empty process; restricting
after it preserves the same actual unique first point. -/
theorem markedFirstValue_restrict_prefix_of_unique
    (ξ : PointMeasure MarkedLengthSpace) (hξ : MarkedTimePrefixFinite ξ)
    (p : MarkedLengthSpace) (hp : IsUniqueFirstMarkedPoint ξ (markedFirstEmbed p))
    (T : ℝ≥0) (f : MarkedLengthSpace → ℝ≥0∞) :
    markedFirstValue f (pointMeasureRestrict (Iic T ×ˢ (univ : Set ℕ))
      (measurableSet_Iic.prod MeasurableSet.univ) ξ) =
      if p.1 ≤ T then f p else 0 := by
  let A : Set MarkedLengthSpace := Iic T ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  let ζ := pointMeasureRestrict A hA ξ
  change markedFirstValue f ζ = _
  by_cases htime : p.1 ≤ T
  · rw [ite_eq_left htime]
    apply markedFirstValue_eq_of_unique f ζ (pointMeasureRestrict_prefixFinite ξ hξ A hA) p
    have hs : {p} ⊆ A := by simpa [A] using htime
    have hfiber : {p.1} ×ˢ (univ : Set ℕ) ⊆ A := by
      intro x hx
      exact ⟨(mem_singleton_iff.mp hx.1) ▸ htime, mem_univ _⟩
    refine ⟨ENNReal.coe_ne_top, (isFirstMarkedPoint_embed _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · change (ξ.toMeasure.restrict A) {p} ≠ 0
      rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.mpr hs]
      exact ((isFirstMarkedPoint_embed _ _).mp hp.2.1).1
    · change (ξ.toMeasure.restrict A) (Iio p.1 ×ˢ univ) = 0
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq
        ((isFirstMarkedPoint_embed _ _).mp hp.2.1).2) bot_le
    · change (ξ.toMeasure.restrict A) ({p.1} ×ˢ univ) = 1
      rw [Measure.restrict_apply ((measurableSet_singleton _).prod MeasurableSet.univ),
        inter_eq_left.mpr hfiber]
      exact hp.2.2
  · rw [ite_eq_right htime]
    apply markedFirstValue_of_zero
    apply Measure.measure_univ_eq_zero.mp
    change (ξ.toMeasure.restrict A) univ = 0
    rw [Measure.restrict_apply_univ]
    exact (isFirstMarkedPoint_gt_iff_void ξ (markedFirstEmbed p) hp.2.1 T).mp
      (show (T : ℝ≥0∞) < (p.1 : ℝ≥0∞) from ENNReal.coe_lt_coe.mpr (lt_of_not_ge htime))

theorem markedFirstValue_restrict_prefix_eq
    (ξ : PointMeasure MarkedLengthSpace) (hξ : MarkedTimePrefixFinite ξ)
    (hp : IsUniqueFirstMarkedPoint ξ (markedFirstSelector ξ))
    (T : ℝ≥0) (f : MarkedLengthSpace → ℝ≥0∞) :
    markedFirstValue f (pointMeasureRestrict (Iic T ×ˢ (univ : Set ℕ))
      (measurableSet_Iic.prod MeasurableSet.univ) ξ) =
      markedFirstValue ((Iic T ×ˢ (univ : Set ℕ)).indicator f) ξ := by
  let p : MarkedLengthSpace := ((markedFirstSelector ξ).1.toNNReal, (markedFirstSelector ξ).2)
  have he : markedFirstEmbed p = markedFirstSelector ξ :=
    Prod.ext (ENNReal.coe_toNNReal hp.1) rfl
  have hu : IsUniqueFirstMarkedPoint ξ (markedFirstEmbed p) := he ▸ hp
  rw [markedFirstValue_restrict_prefix_of_unique ξ hξ p hu,
    markedFirstValue_eq_of_unique _ ξ hξ p hu]
  simp [Set.indicator_apply]

end WP.Probability
