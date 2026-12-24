import Papers.WP.Proof.Intersection.TwoPointPairPolynomial

noncomputable section
namespace WP
open Polynomial
local notation "Z" => (Polynomial.X : Polynomial ℝ)

lemma coeff_X_derivative_real (p : Polynomial ℝ) (n : ℕ) :
    (Z * derivative p).coeff n = (n : ℝ)*p.coeff n := by
  cases n with
  | zero => simp
  | succ n => simp only [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_twoPointPolynomial_cubic (P : PsiTheory) (g n : ℕ) :
    ((1+Z)^3 * twoPointPolynomial P g).coeff n =
      twoPointCoefficient P g n + 3*twoPointCoefficient P g ((n:ℤ)-1) +
      3*twoPointCoefficient P g ((n:ℤ)-2) + twoPointCoefficient P g ((n:ℤ)-3) := by
  have hp : (1 + Z)^3 * twoPointPolynomial P g =
      Z^0 * twoPointPolynomial P g + C 3*(Z^1 * twoPointPolynomial P g) +
      C 3*(Z^2 * twoPointPolynomial P g) + Z^3 * twoPointPolynomial P g := by
    norm_num only [C_ofNat]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul_twoPointPolynomial,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]

/-- The all-genus two-point recursion, with the actual normalized correlators
and exact polynomial one-point source. -/
theorem twoPointCoefficient_recurrence (P : PsiTheory) (g k : ℕ) (hg : 2 ≤ g) :
    (2*(k:ℝ)+3)*twoPointCoefficient P g ((k:ℤ)+1) =
      (2*(g:ℝ)-3-2*k)*twoPointCoefficient P g k +
      4*(g:ℝ)*(twoPointCoefficient P (g-1) k +
        3*twoPointCoefficient P (g-1) ((k:ℤ)-1) +
        3*twoPointCoefficient P (g-1) ((k:ℤ)-2) +
        twoPointCoefficient P (g-1) ((k:ℤ)-3)) + ((1+Z^3)^g).coeff (k+1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff (k+1))
    (twoPointPolynomial_differential_recurrence P g hg)
  have hl : C 2*Z*(1+Z)*derivative (twoPointPolynomial P g) +
      (1+C (3-2*(g:ℝ))*Z)*twoPointPolynomial P g =
    C 2*(Z*derivative (twoPointPolynomial P g)) +
    C 2*(Z*(Z*derivative (twoPointPolynomial P g))) + twoPointPolynomial P g +
    C (3-2*(g:ℝ))*(Z*twoPointPolynomial P g) := by ring
  rw [hl] at h
  simp only [coeff_add, coeff_C_mul, coeff_X_derivative_real, coeff_X_mul,
    coeff_derivative, coeff_twoPointPolynomial, Nat.cast_add, Nat.cast_one] at h
  have hr : C (4*(g:ℝ))*Z*(1+Z)^3*twoPointPolynomial P (g-1) =
      C (4*(g:ℝ))*(Z*((1+Z)^3*twoPointPolynomial P (g-1))) := by ring
  rw [hr, coeff_C_mul, coeff_X_mul, coeff_twoPointPolynomial_cubic] at h
  linear_combination h

end WP
