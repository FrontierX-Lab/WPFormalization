import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! The degree-two factors in a finite sum of decomposable Darboux
terms commute and square to zero. The exact top-power coefficient is a
factorial, including the zero-dimensional case. -/

noncomputable section
set_option autoImplicit false

open Finset
open scoped BigOperators Function

namespace WP.V5.Local.WPSource

/-- A sum of commuting square-zero elements has its top power equal to
the factorial times the product of the individual elements. -/
theorem sum_pow_card_of_commute_sq_zero {ι A : Type*} [Fintype ι] [Semiring A]
    (f : ι → A) (hComm : ∀ i j, Commute (f i) (f j)) (hSq : ∀ i, f i * f i = 0) :
    (∑ i, f i) ^ Fintype.card ι =
      (Fintype.card ι).factorial *
        Finset.univ.noncommProd f (fun i _ j _ _ => hComm i j) := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute univ f (fun i _ j _ _ => hComm i j)]
  let one : ι → ℕ := fun _ => 1
  have hOne : one ∈ piAntidiag (univ : Finset ι) (Fintype.card ι) := by
    rw [mem_piAntidiag]
    simp [one]
  rw [Finset.sum_eq_single one]
  · have hCoef : Nat.multinomial (univ : Finset ι) one = (Fintype.card ι).factorial := by
      simpa [one] using Nat.multinomial_spec (univ : Finset ι) one
    rw [hCoef]
    congr 1
    apply Finset.noncommProd_congr rfl
    intro i _
    simp [one]
  · intro k hk hNe
    obtain ⟨j,hj⟩ : ∃ j, 2 ≤ k j := by
      by_contra! h
      have hLe (i : ι) : k i ≤ (1 : ℕ) := by have := h i; omega
      have hSum : ∑ i, k i = ∑ _ : ι, (1 : ℕ) := by
        simpa using (mem_piAntidiag.mp hk).1
      exact hNe (funext fun i =>
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hLe i)).mp hSum i (mem_univ i))
    have hZero : f j ^ k j = 0 := by
      rw [show k j = 2 + (k j - 2) by omega, pow_add, pow_two, hSq, zero_mul]
    have hMem : j ∈ (univ : Finset ι) := mem_univ j
    rw [← Finset.insert_erase hMem, Finset.noncommProd_insert_of_notMem]
    · rw [hZero, zero_mul, mul_zero]
    · exact Finset.notMem_erase _ _
  · exact fun h => False.elim (h hOne)

end WP.V5.Local.WPSource
