import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Deterministic finite-set Möbius inversion on the canonical configuration
type, with the exact alternating signs used by forwardDifference. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
universe u
namespace WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial
variable {α : Type u} [DecidableEq α]

def subsetDifference (F : Configuration α → ℝ) (s : Finset α) : ℝ := by
  classical
  exact ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * F ⟨t⟩

theorem subsetDifference_insert (F : Configuration α → ℝ)
    (s : Finset α) (a : α) (ha : a ∉ s) :
    subsetDifference F (insert a s) =
      subsetDifference (fun q => F ⟨insert a q.atoms⟩ - F q) s := by
  classical
  unfold subsetDifference
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have hat : a ∉ t := Finset.notMem_mono hts ha
  have hcard := Finset.card_le_card hts
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hat]
  rw [show s.card + 1 - t.card = (s.card - t.card) + 1 by omega,
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega, pow_succ]
  ring

theorem sum_subsetDifference (F : Configuration α → ℝ) (s : Finset α) :
    (∑ t ∈ s.powerset, subsetDifference F t) = F ⟨s⟩ := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp [subsetDifference]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ih]
    have he : (∑ t ∈ s.powerset, subsetDifference F (insert a t)) =
        F ⟨insert a s⟩ - F ⟨s⟩ := by
      calc
        _ = ∑ t ∈ s.powerset,
            subsetDifference (fun q => F ⟨insert a q.atoms⟩ - F q) t := by
          apply Finset.sum_congr rfl
          intro t ht
          exact subsetDifference_insert F t a
            (Finset.notMem_mono (Finset.mem_powerset.mp ht) ha)
        _ = _ := ih _
    rw [he]
    ring

theorem forwardDifference_eq_subsetDifference (F : Configuration α → ℝ)
    (j : ℕ) (a : Fin j → α) (ha : Function.Injective a) :
    forwardDifference F j a = subsetDifference F (Finset.univ.image a) := by
  classical
  unfold forwardDifference subsetDifference
  rw [Finset.powerset_image, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro t _
    rw [Finset.card_image_of_injective _ ha, Finset.card_image_of_injective _ ha,
      Finset.card_univ, Fintype.card_fin]
    congr 2
    congr 1
    ext x
    simp only [Finset.mem_image]
  · exact fun _ _ _ _ h => Finset.image_injective ha h

end WP.V5.Local.Factorial.InversionProof
