import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum
import Mathlib.Basic.Real.Basic

noncomputable section
open Set

namespace WP.Geometry.FinitePermutationQuotients

open Classical in
/-- Every actual finite quotient partitions the original real finite sum into its true
fibers, without a chosen orbit list or a supplied partition identity. -/
theorem sum_quotient_fibers {α : Type*} [Fintype α] (s : Setoid α) (f : α → ℝ) :
    (∑ x, f x) = ∑ q : Quotient s, ∑ x : {x : α // Quotient.mk s x = q}, f x := by
  have h := Equiv.sum_comp (Equiv.sigmaFiberEquiv (Quotient.mk s)) f
  rw [Fintype.sum_sigma] at h
  exact h.symm

/-- The actual two-element-orbit equivalence relation of a genuine involution. -/
def involutionSetoid {α : Type*} (τ : α → α) (hτ : Function.Involutive τ) : Setoid α where
  r a b := a = b ∨ τ a = b
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← h, hτ])
    · intro a b c hab hbc
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inl (by rw [← hbc, ← hab, hτ])

open Classical in
/-- Each true quotient fiber of a fixed-point-free involution has exactly two members. -/
theorem involution_quotient_fiber_card {α : Type*} [Fintype α] (τ : α → α)
    (hτ : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x) (q : Quotient (involutionSetoid τ hτ)) :
    Fintype.card {x : α // Quotient.mk (involutionSetoid τ hτ) x = q} = 2 := by
  induction q using Quotient.inductionOn with
  | h i =>
    rw [Fintype.card_of_subtype ({i, τ i} : Finset α)]
    · exact Finset.card_pair (Ne.symm (hfree i))
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, Quotient.eq]
      change (x = i ∨ x = τ i) ↔ (x = i ∨ τ x = i)
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [h, hτ])
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [← h, hτ])

open Classical in
/-- The quotient here is an actual finite type; every class is counted once and every
original member occurs in its actual two-element fiber. -/
theorem card_eq_two_mul_involution_quotient {α : Type*} [Fintype α] (τ : α → α)
    (hτ : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x) :
    Fintype.card α = 2 * Nat.card (Quotient (involutionSetoid τ hτ)) := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (involutionSetoid τ hτ)))
  rw [Fintype.card_sigma] at h
  simp_rw [involution_quotient_fiber_card τ hτ hfree] at h
  simpa only [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] using h.symm

end WP.Geometry.FinitePermutationQuotients
