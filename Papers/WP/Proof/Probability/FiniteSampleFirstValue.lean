import Papers.WP.Proof.Probability.MarkedFirstUniqueness
import Papers.WP.Proof.Probability.FiniteSampleMinimumIntegral

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped ENNReal NNReal Classical

theorem finiteSamplePointMeasure_prefixFinite {n : ℕ} (x : Fin n → MarkedLengthSpace) :
    MarkedTimePrefixFinite (finiteSamplePointMeasure x) := by
  let : IsFiniteMeasure (finiteSamplePointMeasure x).toMeasure := by
    change IsFiniteMeasure (∑ i, Measure.dirac (x i))
    infer_instance
  exact fun _ => measure_lt_top _ _

theorem finiteSample_uniqueFirst_of_strictMin {n : ℕ} (x : Fin n → MarkedLengthSpace)
    (i : Fin n) (hmin : ∀ j, j ≠ i → (x i).1 < (x j).1) :
    IsUniqueFirstMarkedPoint (finiteSamplePointMeasure x) (markedFirstEmbed (x i)) := by
  have hfiber : (finiteSamplePointMeasure x).toMeasure ({(x i).1} ×ˢ (univ : Set ℕ)) = 1 := by
    change (∑ j, Measure.dirac (x j)) _ = _
    rw [Measure.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Measure.dirac_apply' _ ((measurableSet_singleton _).prod MeasurableSet.univ)]
      simp [ne_of_gt (hmin j hji)]
    · simp
  refine ⟨ENNReal.coe_ne_top, (isFirstMarkedPoint_embed _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · change (∑ j, Measure.dirac (x j)) {x i} ≠ 0
    rw [Measure.finsetSum_apply]
    have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      bot_le (a := (Measure.dirac (x j)) {x i})) (Finset.mem_univ i)
    have hpos : (0 : ℝ≥0∞) < ∑ j : Fin n, (Measure.dirac (x j)) {x i} := by
      apply lt_of_lt_of_le _ hle
      simp
    exact hpos.ne'
  · change (∑ j, Measure.dirac (x j)) (Iio (x i).1 ×ˢ (univ : Set ℕ)) = 0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Measure.dirac_apply' _ (measurableSet_Iio.prod MeasurableSet.univ)]
    have hj : (x i).1 ≤ (x j).1 := by
      by_cases hji : j = i
      · subst j; exact le_rfl
      · exact (hmin j hji).le
    simp [not_lt_of_ge hj]
  · simpa only [markedFirstEmbed, ENNReal.toNNReal_coe] using hfiber

/-- On a sample with distinct times, the genuine selector observable equals
the sum over strict-minimum coordinates. -/
theorem finiteSample_firstValue_eq_sum {n : ℕ} (x : Fin (n + 1) → MarkedLengthSpace)
    (hx : Pairwise (fun i j => (x i).1 ≠ (x j).1)) (f : MarkedLengthSpace → ℝ≥0∞) :
    markedFirstValue f (finiteSamplePointMeasure x) =
      ∑ i : Fin (n + 1), sampleMinimumWeight Prod.fst f i x := by
  obtain ⟨i, _, hmin⟩ := Set.exists_min_image (univ : Set (Fin (n + 1)))
    (fun i => (x i).1) (Set.toFinite _) ⟨0, mem_univ _⟩
  have hstrict (j : Fin (n + 1)) (hji : j ≠ i) : (x i).1 < (x j).1 :=
    lt_of_le_of_ne (hmin j (mem_univ _)) (hx (Ne.symm hji))
  rw [markedFirstValue_eq_of_unique f _ (finiteSamplePointMeasure_prefixFinite x) _
    (finiteSample_uniqueFirst_of_strictMin x i hstrict)]
  rw [Finset.sum_eq_single i]
  · change f (x i) = if ∀ j, j ≠ i → (x i).1 < (x j).1 then f (x i) else 0
    rw [ite_eq_left hstrict]
  · intro j _ hji
    have hn : ¬∀ k, k ≠ j → (x j).1 < (x k).1 := by
      intro h
      exact (not_lt_of_ge (hstrict j hji).le) (h i (Ne.symm hji))
    simp only [sampleMinimumWeight, hn, ite_false]
  · simp

end WP.Probability
