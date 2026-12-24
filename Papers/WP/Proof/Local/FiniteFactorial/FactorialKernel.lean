import Papers.WP.Proof.Local.FiniteFactorial.CountingPower

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof
variable {α : Type u} [MeasurableSpace α] [StandardBorelSpace α]

theorem measurableSet_injective (j : ℕ) :
    MeasurableSet {a : Fin j → α | Function.Injective a} := by
  change MeasurableSet {a : Fin j → α | ∀ i k, a i = a k → i = k}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro k
  by_cases h : i = k
  · simp [h]
  · have he : {a : Fin j → α | a i = a k → i = k} = {a | a i ≠ a k} := by
      ext a
      simp [h]
    rw [he]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply k)).compl

theorem orderedFactorialMeasure_eq_restrict (q : Configuration α) (j : ℕ) :
    orderedFactorialMeasure q j =
      (countingPower q j).restrict {a | Function.Injective a} := by
  ext s hs
  rw [Measure.restrict_apply hs, countingPower_eq_sum, Measure.finsetSum_apply]
  unfold orderedFactorialMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hs.inter (measurableSet_injective j))]
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin j → q.atoms => Function.Injective t),
        s.indicator 1 (fun i => (t i).val) :=
      (Finset.sum_subtype (F := Fintype.ofFinite _) _ (by simp)
        (fun t : Fin j → q.atoms => s.indicator 1 (fun i => (t i).val))).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      have hi : Function.Injective (fun i => (t i).val) ↔ Function.Injective t := by
        constructor
        · intro h i k hik
          exact h (congrArg Subtype.val hik)
        · exact fun h => Subtype.val_injective.comp h
      simp only [Set.indicator, Pi.one_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hi]
      split_ifs <;> simp_all

theorem measurable_orderedFactorialMeasure (j : ℕ) :
    Measurable (fun q : Configuration α => orderedFactorialMeasure q j) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [orderedFactorialMeasure_eq_restrict, Measure.restrict_apply hs]
  exact (Measure.measurable_coe (hs.inter (measurableSet_injective j))).comp
    (measurable_countingPower j)

end WP.V5.Local.Factorial.ExpectedProof
