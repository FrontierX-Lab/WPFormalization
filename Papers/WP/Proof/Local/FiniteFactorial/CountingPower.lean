import Papers.WP.Proof.Local.FiniteFactorial.PointwiseMeasureInversion
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof
variable {α : Type u} [MeasurableSpace α]

instance countingMeasure_finite (q : Configuration α) :
    IsFiniteMeasure q.countingMeasure := by
  unfold Configuration.countingMeasure
  infer_instance

theorem measurable_countingMeasure :
    Measurable (Configuration.countingMeasure (α := α)) :=
  comap_measurable _

def countingPower (q : Configuration α) (j : ℕ) : Measure (Fin j → α) :=
  Measure.pi (fun _ : Fin j => q.countingMeasure)

instance countingPower_finite (q : Configuration α) (j : ℕ) :
    IsFiniteMeasure (countingPower q j) := by
  unfold countingPower
  infer_instance

theorem measurable_countingPower (j : ℕ) :
    Measurable (fun q : Configuration α => countingPower q j) := by
  classical
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hs
    simp only [countingPower, Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Measure.measurable_coe (hs i)).comp measurable_countingMeasure
  · simp only [countingPower, Measure.pi_univ]
    exact Finset.measurable_fun_prod _ fun _ _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_countingMeasure

theorem countingMeasure_apply (q : Configuration α) (s : Set α) (hs : MeasurableSet s) :
    q.countingMeasure s = ∑ x : q.atoms, if x.val ∈ s then (1 : ℝ≥0∞) else 0 := by
  classical
  unfold Configuration.countingMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hs]
  exact (Finset.sum_attach _ _).symm

theorem countingPower_eq_sum (q : Configuration α) (j : ℕ) :
    countingPower q j = ∑ t : Fin j → q.atoms,
      Measure.dirac (fun i => (t i).val) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [countingMeasure_apply q _ (hs _)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∀ i, (t i).val ∈ s i <;>
    simp [Set.indicator, Fintype.prod_boole, ht]

end WP.V5.Local.Factorial.ExpectedProof
