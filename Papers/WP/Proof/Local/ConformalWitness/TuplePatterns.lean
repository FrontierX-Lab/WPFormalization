import Papers.WP.Proof.Local.FiniteFactorial.CountingPower

/-! Finite geometric tuple tests on the original counting sigma algebra.
No measurable atom enumeration or replacement measurable structure is used. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical

universe u

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof

variable {G : Type u} [MeasurableSpace G]

/-- An actual finite tuple of atoms, allowing relations and repeated elements.
Distinctness, if required by a geometric pattern, is part of P itself. -/
def hasTuple (j : ℕ) (P : Set (Fin j → G)) (q : Configuration G) : Prop :=
  ∃ a : Fin j → G, (∀ i, a i ∈ q.atoms) ∧ a ∈ P

/-- The event is detected by the genuine product counting measure. -/
theorem hasTuple_iff_countingPower_ne_zero (j : ℕ) (P : Set (Fin j → G))
    (hP : MeasurableSet P) (q : Configuration G) :
    hasTuple j P q ↔ countingPower q j P ≠ 0 := by
  have he : hasTuple j P q ↔ ∃ t : Fin j → q.atoms, (fun i => (t i).val) ∈ P := by
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨fun i => ⟨a i, ha i⟩, h⟩
    · rintro ⟨t, ht⟩
      exact ⟨fun i => (t i).val, fun i => (t i).property, ht⟩
  rw [he, countingPower_eq_sum, Measure.finsetSum_apply]
  simp [Measure.dirac_apply' _ hP, Set.indicator]

theorem measurableSet_hasTuple (j : ℕ) (P : Set (Fin j → G)) (hP : MeasurableSet P) :
    MeasurableSet {q : Configuration G | hasTuple j P q} := by
  have he : {q : Configuration G | hasTuple j P q} = {q | countingPower q j P ≠ 0} := by
    ext q
    exact hasTuple_iff_countingPower_ne_zero j P hP q
  rw [he]
  exact (measurableSet_eq_fun
    ((Measure.measurable_coe hP).comp (measurable_countingPower j)) measurable_const).compl

end WP.V5.Local.ConformalWitness
