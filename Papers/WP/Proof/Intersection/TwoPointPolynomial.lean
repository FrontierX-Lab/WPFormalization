import Papers.WP.Proof.Intersection.TwoPointKdVRecurrence
import Papers.WP.Proof.Intersection.TwoPointPolynomialIdentity

/-! The finite polynomials of actual one-zero three-point correlators. -/
noncomputable section
namespace WP
open Polynomial

/-- The standard one-point normalization. -/
def twoPointScale (g : ℕ) : ℝ := 24 ^ g * g.factorial

lemma twoPointScale_pos (g : ℕ) : 0 < twoPointScale g := by
  unfold twoPointScale
  positivity

lemma twoPointScale_succ (g : ℕ) :
    twoPointScale (g + 1) = 24 * ((g : ℝ) + 1) * twoPointScale g := by
  simp only [twoPointScale, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

lemma twoPointScale_choose (g j : ℕ) (hj : j ≤ g) :
    twoPointScale g = (g.choose j : ℝ) * twoPointScale j * twoPointScale (g - j) := by
  have hf : (g.choose j : ℝ) * j.factorial * (g - j).factorial = g.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold twoPointScale
  have hp : (24 : ℝ) ^ g = 24 ^ j * 24 ^ (g - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hp, ← hf]
  ring

/-- Every coefficient is an actual stable correlator, including g=0,n=0. -/
def twoPointAugmentedCoefficient (P : PsiTheory) (g n : ℕ) : ℝ :=
  twoPointScale g * P.psi g [0, (n : ℤ), 3 * (g : ℤ) - n]

def twoPointAugmentedPolynomial (P : PsiTheory) (g : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (3 * g + 1), monomial n (twoPointAugmentedCoefficient P g n)

lemma twoPointAugmentedCoefficient_eq_zero (P : PsiTheory) (g n : ℕ) (hn : 3 * g < n) :
    twoPointAugmentedCoefficient P g n = 0 := by
  unfold twoPointAugmentedCoefficient
  have hz : P.psi g [0, (n : ℤ), 3 * (g : ℤ) - n] = 0 := by
    apply P.vanish
    right
    left
    exact ⟨3 * (g : ℤ) - n, by simp, by omega⟩
  rw [hz, mul_zero]

@[simp] lemma coeff_twoPointAugmentedPolynomial (P : PsiTheory) (g n : ℕ) :
    (twoPointAugmentedPolynomial P g).coeff n = twoPointAugmentedCoefficient P g n := by
  by_cases hn : n < 3 * g + 1
  · simp [twoPointAugmentedPolynomial, Polynomial.coeff_monomial, hn]
  · have hz := twoPointAugmentedCoefficient_eq_zero P g n (by omega)
    simp [twoPointAugmentedPolynomial, Polynomial.coeff_monomial, hn, hz]

@[simp] lemma twoPointAugmentedPolynomial_zero (P : PsiTheory) :
    twoPointAugmentedPolynomial P 0 = 1 := by
  simp [twoPointAugmentedPolynomial, twoPointAugmentedCoefficient, twoPointScale, P.base₀]

lemma coeff_X_pow_mul_twoPointAugmentedPolynomial (P : PsiTheory) (g r n : ℕ) :
    ((Polynomial.X : Polynomial ℝ) ^ r * twoPointAugmentedPolynomial P g).coeff n =
      twoPointScale g * P.psi g [0, (n : ℤ) - r, 3 * (g : ℤ) - ((n : ℤ) - r)] := by
  rw [coeff_X_pow_mul']
  by_cases h : r ≤ n
  · rw [ite_eq_left h, coeff_twoPointAugmentedPolynomial]
    unfold twoPointAugmentedCoefficient
    rw [Int.natCast_sub h]
  · rw [ite_eq_right h]
    have hz : P.psi g [0, (n : ℤ) - r, 3 * (g : ℤ) - ((n : ℤ) - r)] = 0 := by
      apply P.vanish
      right
      left
      exact ⟨(n : ℤ) - r, by simp, by omega⟩
    rw [hz, mul_zero]

lemma twoPointScale_singletonSplit (P : PsiTheory) (g j : ℕ) (hj : j ≤ g) (a b : ℤ)
    (hab : a + b = 3 * (g : ℤ)) :
    twoPointScale g * (P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b]) =
      if a = 3 * (j : ℤ) then (g.choose j : ℝ) else 0 := by
  rw [psi_twoZeros_single_exact, psi_twoZeros_single_exact]
  change twoPointScale g *
    ((if a = 3 * (j : ℤ) then 1 / twoPointScale j else 0) *
      (if b = 3 * ((g - j : ℕ) : ℤ) then 1 / twoPointScale (g - j) else 0)) = _
  by_cases ha : a = 3 * (j : ℤ)
  · have hb : b = 3 * ((g - j : ℕ) : ℤ) := by omega
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, twoPointScale_choose g j hj]
    field_simp [ne_of_gt (twoPointScale_pos j), ne_of_gt (twoPointScale_pos (g - j))]
  · simp [ha]

end WP
