import Papers.WP.Proof.Intersection.TwoPointPolynomial

noncomputable section
namespace WP
open Polynomial
local notation "Z" => (Polynomial.X : Polynomial ℝ)

lemma coeff_twoPointForcing (g n : ℕ) :
    ((1 + Z ^ 3) ^ g).coeff n =
      ∑ j ∈ Finset.range (g + 1), if (n : ℤ) = 3 * (j : ℤ) then (g.choose j : ℝ) else 0 := by
  rw [add_comm (1 : Polynomial ℝ), add_pow]
  simp only [one_pow, mul_one, ← pow_mul, finsetSum_coeff, coeff_mul_natCast, coeff_X_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have he : n = 3 * j ↔ (n : ℤ) = 3 * (j : ℤ) := by omega
  simp only [he]
  split_ifs <;> simp

lemma coeff_twoPointCubic (P : PsiTheory) (g n : ℕ) :
    ((1 + Z) ^ 3 * twoPointAugmentedPolynomial P g).coeff n =
      twoPointScale g *
        (P.psi g [0, (n : ℤ), 3 * (g : ℤ) - n] +
        3 * P.psi g [0, (n : ℤ) - 1, 3 * (g : ℤ) - ((n : ℤ) - 1)] +
        3 * P.psi g [0, (n : ℤ) - 2, 3 * (g : ℤ) - ((n : ℤ) - 2)] +
        P.psi g [0, (n : ℤ) - 3, 3 * (g : ℤ) - ((n : ℤ) - 3)]) := by
  have hp : (1 + Z) ^ 3 * twoPointAugmentedPolynomial P g =
      Z^0 * twoPointAugmentedPolynomial P g +
      C 3 * (Z^1 * twoPointAugmentedPolynomial P g) +
      C 3 * (Z^2 * twoPointAugmentedPolynomial P g) +
      Z^3 * twoPointAugmentedPolynomial P g := by norm_num only [C_ofNat]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul_twoPointAugmentedPolynomial,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  ring

lemma twoPointScale_separating (P : PsiTheory) (g n : ℕ) :
    twoPointScale g * (∑ j ∈ Finset.range (g + 1),
      P.psi j [0, 0, (n : ℤ)] * P.psi (g - j) [0, 0, 3 * (g : ℤ) - n]) =
      ((1 + Z ^ 3) ^ g).coeff n := by
  rw [Finset.mul_sum, coeff_twoPointForcing]
  apply Finset.sum_congr rfl
  intro j hj
  exact twoPointScale_singletonSplit P g j (by have := Finset.mem_range.mp hj; omega) _ _ (by ring)

lemma twoPointAugmentedPolynomial_recurrence (P : PsiTheory) (g : ℕ) :
    C (2 * ((g : ℝ) + 1) + 1) * twoPointAugmentedPolynomial P (g + 1) =
      C (2 * ((g : ℝ) + 1)) * (1 + Z)^3 * twoPointAugmentedPolynomial P g +
        (1 + Z^3)^(g+1) := by
  ext n
  rw [coeff_C_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_twoPointCubic,
    coeff_twoPointAugmentedPolynomial]
  unfold twoPointAugmentedCoefficient
  rw [← twoPointScale_separating P (g+1) n]
  by_cases hn : n ≤ 3 * (g+1)
  · have h := psi_oneZero_pair_kdv P (g+1) (by omega) (n : ℤ)
      (3 * ((g+1 : ℕ) : ℤ) - n) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
    have h1 : 3*((g:ℤ)+1)-(n:ℤ)-1 = 3*(g:ℤ)-((n:ℤ)-2) := by ring
    have h2 : 3*((g:ℤ)+1)-(n:ℤ)-2 = 3*(g:ℤ)-((n:ℤ)-1) := by ring
    have h3 : 3*((g:ℤ)+1)-(n:ℤ)-3 = 3*(g:ℤ)-(n:ℤ) := by ring
    have h0 : 3*((g:ℤ)+1)-(n:ℤ) = 3*(g:ℤ)-((n:ℤ)-3) := by ring
    rw [h1,h2,h3,h0] at h
    rw [twoPointScale_succ, h0]
    linear_combination (24 * ((g : ℝ) + 1) * twoPointScale g) * h
  · have hn' : 3 * (g+1) < n := by omega
    have hz (r : ℤ) (hr : 0 ≤ r) (hr' : r ≤ 3) :
        P.psi g [0, (n:ℤ)-r, 3*(g:ℤ)-((n:ℤ)-r)] = 0 := by
      apply P.vanish
      right
      left
      exact ⟨3*(g:ℤ)-((n:ℤ)-r), by simp, by omega⟩
    have hleft := twoPointAugmentedCoefficient_eq_zero P (g+1) n hn'
    unfold twoPointAugmentedCoefficient at hleft
    have hsum : (∑ j ∈ Finset.range (g+1+1), P.psi j [0,0,(n:ℤ)] *
        P.psi (g+1-j) [0,0,3*((g+1:ℕ):ℤ)-n]) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hh : P.psi (g+1-j) [0,0,3*((g+1:ℕ):ℤ)-n] = 0 := by
        apply P.vanish
        right
        left
        exact ⟨3*((g+1:ℕ):ℤ)-n, by simp, by omega⟩
      rw [hh, mul_zero]
    have hz0 := hz 0 (by omega) (by omega)
    simp only [sub_zero] at hz0
    rw [hleft, hsum, hz0, hz 1 (by omega) (by omega), hz 2 (by omega) (by omega),
      hz 3 (by omega) (by omega)]
    ring

/-- The actual stable-correlator polynomial satisfies the Zograf differential identity. -/
theorem twoPointAugmentedPolynomial_differential_identity (P : PsiTheory) (g : ℕ) :
    twoPointDifferentialOperator (g : ℝ) (twoPointAugmentedPolynomial P g) =
      (1-Z)*(1+Z^3)^g := by
  exact twoPoint_polynomial_differential_identity (twoPointAugmentedPolynomial P)
    (twoPointAugmentedPolynomial_zero P) (twoPointAugmentedPolynomial_recurrence P) g

end WP
