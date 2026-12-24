import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Algebra.Hom

/-! Recover the same finite-cover multiplier in all mixed top intersections
from finitely many unmixed powers. The parameter values can be chosen before
constructing the cycles, and the divisor class algebras may be infinite dimensional. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.NefFoundations

variable {F A B : Type*} [Field F] [CharZero F] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B]

private theorem mixed_vanishes_of_top_powers (I : A →ₗ[F] F) (x y : A)
    (n : ℕ) {ι : Type*} [Fintype ι] (t : ι → F) (ht : Function.Injective t)
    (hcard : n < Fintype.card ι)
    (h : ∀ i, I ((t i • x + y) ^ n) = 0) (k : ℕ) (hk : k ≤ n) :
    I (x ^ k * y ^ (n - k)) = 0 := by
  let c (j : ℕ) := I (x ^ j * y ^ (n - j) * (n.choose j : A))
  let P : F[X] := ∑ j ∈ Finset.range (n + 1), monomial j (c j)
  have hdeg : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hval (i : ι) : eval (t i) P = 0 := by
    rw [← h i, add_pow, map_sum]
    unfold P
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial, smul_pow, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P ht hval (lt_of_le_of_lt hdeg hcard)
  have hc : P.coeff k = c k := by
    unfold P
    rw [finsetSum_coeff,
      Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · simp
    · intro j _ hj
      simp [coeff_monomial, hj]
  rw [hp, coeff_zero] at hc
  have hn : (n.choose k : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  unfold c at hc
  rw [mul_comm _ (n.choose k : A), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left hn

/-- In dimension n, a top-degree comparison on n+1 distinct members of a
pencil suffices for all mixed monomials in its two classes. The scalar on
the right is fixed across the pencil. -/
theorem actualMixedTopDegree_of_pencil
    (I : A →ₗ[F] F) (J : B →ₗ[F] F) (pull : A →ₐ[F] B) (x y : A)
    (n : ℕ) (degree : F) {ι : Type*} [Fintype ι] (t : ι → F)
    (ht : Function.Injective t) (hcard : n < Fintype.card ι)
    (h : ∀ i, J (pull ((t i • x + y) ^ n)) = degree * I ((t i • x + y) ^ n))
    (k : ℕ) (hk : k ≤ n) :
    J (pull x ^ k * pull y ^ (n - k)) = degree * I (x ^ k * y ^ (n - k)) := by
  let L := J.comp pull.toLinearMap - degree • I
  have hL (a : A) : L a = J (pull a) - degree * I a := rfl
  have h0 (i : ι) : L ((t i • x + y) ^ n) = 0 := by rw [hL, h i, sub_self]
  have he := mixed_vanishes_of_top_powers L x y n t ht hcard h0 k hk
  rw [hL, sub_eq_zero, map_mul, map_pow, map_pow] at he
  exact he

end WP.NefFoundations
