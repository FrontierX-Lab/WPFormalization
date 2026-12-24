import Papers.WP.Proof.External.Classical.ActualCommonGeometryViaCofinalRows

/-! A row of mixed degrees for (m x + y, y) has no interior gaps for
all sufficiently large natural m. This uses only polynomial identities. -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter

namespace WP.NefFoundations

variable {A : Type} [CommRing A] [Algebra ℝ A] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ)

def twistPolynomial (k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (d - k + 1),
    monomial i (((d - k).choose i : ℝ) * I (x ^ i * y ^ (d - i)))

theorem twistPolynomial_eval (k : ℕ) (hk : k ≤ d) (m : ℝ) :
    (twistPolynomial I x y d k).eval m = I ((m • x + y) ^ (d - k) * y ^ k) := by
  rw [twistPolynomial, eval_finsetSum, add_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hil := Finset.mem_range.mp hi
  rw [eval_monomial, _root_.smul_pow, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    mul_right_comm _ ((Nat.choose _ _ : ℕ) : A), mul_assoc (x ^ i), ← pow_add,
    show d - k - i + k = d - i by omega, map_smul, smul_eq_mul, mul_comm _ (Nat.cast _),
    ← nsmul_eq_mul _ (x ^ i * y ^ (d - i)), map_nsmul, nsmul_eq_mul]
  ring

theorem twistPolynomial_zero_succ (k : ℕ) (hk : k < d)
    (h : twistPolynomial I x y d k = 0) : twistPolynomial I x y d (k + 1) = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hil := Finset.mem_range.mp hi
  have his : i ∈ Finset.range (d - k + 1) := Finset.mem_range.mpr (by omega)
  have hh := congrArg (fun P : ℝ[X] => P.coeff i) h
  simp only [twistPolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    ite_eq_left his, coeff_zero] at hh
  have hp : 0 < ((d - k).choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [(mul_eq_zero.mp hh).resolve_left hp.ne', mul_zero, map_zero]

theorem twistPolynomial_no_gaps :
    ∀ᶠ m : ℕ in atTop, ∀ k, k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) = 0 →
      I (((m : ℝ) • x + y) ^ (d - (k + 1)) * y ^ (k + 1)) = 0 := by
  apply (eventually_all_finite (Set.finite_lt_nat d)).mpr
  intro k hk
  change k < d at hk
  by_cases hp : twistPolynomial I x y d k = 0
  · filter_upwards with m _
    rw [← twistPolynomial_eval I x y d _ hk, twistPolynomial_zero_succ I x y d k hk hp,
      eval_zero]
  obtain ⟨c, hc⟩ := (finite_setOfPred_isRoot hp).bddAbove
  obtain ⟨N, hn⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop N] with m hm h
  rw [← twistPolynomial_eval I x y d k hk.le] at h
  exact (not_le.mpr (hn.trans_le (Nat.cast_le.mpr hm)) (hc h)).elim

end WP.NefFoundations
