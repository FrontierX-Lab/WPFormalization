import Papers.WP.Proof.Local.FiniteFactorial.DeterministicInversion
import Papers.WP.Proof.Local.FiniteFactorial.MeasurableImages

/-! The deterministic inversion expressed with the literal canonical
ordered factorial measures, not a replacement counting measure. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
universe u
namespace WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial
variable {α : Type u} [MeasurableSpace α]

theorem orderedFactorialMeasure_univ (q : Configuration α) (j : ℕ) :
    orderedFactorialMeasure q j Set.univ =
      (q.atoms.card.descFactorial j : ℝ≥0∞) := by
  classical
  unfold orderedFactorialMeasure
  simp only [Measure.finsetSum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  exact orderedTuple_card q.atoms j

instance orderedFactorialMeasure_finite (q : Configuration α) (j : ℕ) :
    IsFiniteMeasure (orderedFactorialMeasure q j) := by
  constructor
  rw [orderedFactorialMeasure_univ]
  exact ENNReal.natCast_lt_top _

variable [StandardBorelSpace α]

theorem integral_orderedFactorialMeasure (q : Configuration α) (j : ℕ)
    (f : (Fin j → α) → ℝ) :
    (∫ a, f a ∂orderedFactorialMeasure q j) =
      ∑ t : OrderedTuple q.atoms j, f (fun i => (t.val i).val) := by
  classical
  unfold orderedFactorialMeasure
  rw [integral_finsetSum_measure]
  · simp only [integral_dirac]
  · intro t _
    exact integrable_dirac (by simp)

theorem pointwise_factorial_inversion (F : Configuration α → ℝ)
    (q : Configuration α) (M : ℕ) (hM : q.atoms.card ≤ M) :
    F q = F emptyConfiguration +
      ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
        ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j := by
  classical
  simp_rw [integral_orderedFactorialMeasure]
  exact deterministic_factorial_inversion F q M hM

end WP.V5.Local.Factorial.InversionProof
