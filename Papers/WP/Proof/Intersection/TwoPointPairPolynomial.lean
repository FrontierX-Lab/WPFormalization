import Papers.WP.Proof.Intersection.TwoPointPolynomialRecurrence

noncomputable section
namespace WP
open Polynomial
local notation "Z" => (Polynomial.X : Polynomial ℝ)

/-- Signed coefficients of the actual normalized two-point correlator. -/
def twoPointCoefficient (P : PsiTheory) (g : ℕ) (k : ℤ) : ℝ :=
  twoPointScale g * P.psi g [k, 3 * (g : ℤ) - 1 - k]

def twoPointPolynomial (P : PsiTheory) (g : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (3*g), monomial n (twoPointCoefficient P g n)

lemma twoPointCoefficient_of_neg (P : PsiTheory) (g : ℕ) (k : ℤ) (hk : k < 0) :
    twoPointCoefficient P g k = 0 := by
  unfold twoPointCoefficient
  rw [P.vanish g _ (Or.inr (Or.inl ⟨k, by simp, hk⟩)), mul_zero]

lemma twoPointCoefficient_of_gt (P : PsiTheory) (g : ℕ) (k : ℤ)
    (hk : 3*(g:ℤ)-1 < k) : twoPointCoefficient P g k = 0 := by
  unfold twoPointCoefficient
  rw [P.vanish g _ (Or.inr (Or.inl ⟨3*(g:ℤ)-1-k, by simp, by omega⟩)), mul_zero]

@[simp] lemma coeff_twoPointPolynomial (P : PsiTheory) (g n : ℕ) :
    (twoPointPolynomial P g).coeff n = twoPointCoefficient P g n := by
  by_cases hn : n < 3*g
  · simp [twoPointPolynomial, Polynomial.coeff_monomial, hn]
  · have hz := twoPointCoefficient_of_gt P g n (by omega)
    simp [twoPointPolynomial, Polynomial.coeff_monomial, hn, hz]

lemma coeff_X_pow_mul_twoPointPolynomial (P : PsiTheory) (g r n : ℕ) :
    (Z ^ r * twoPointPolynomial P g).coeff n = twoPointCoefficient P g ((n : ℤ)-r) := by
  rw [coeff_X_pow_mul']
  by_cases h : r ≤ n
  · rw [ite_eq_left h, coeff_twoPointPolynomial, Int.natCast_sub h]
  · rw [ite_eq_right h, twoPointCoefficient_of_neg P g _ (by omega)]

lemma twoPointAugmentedCoefficient_pair (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) (n : ℕ) :
    twoPointAugmentedCoefficient P g n =
      twoPointCoefficient P g (n : ℤ) + twoPointCoefficient P g ((n:ℤ)-1) := by
  have h := zeroDescendants_pair_step P g hg 0 (n:ℤ) (3*(g:ℤ)-n)
  simp only [zeroDescendants, Nat.reduceAdd, List.replicate_zero, List.nil_append,
    List.replicate_one, List.cons_append] at h
  unfold twoPointAugmentedCoefficient twoPointCoefficient
  have h1 : 3*(g:ℤ)-n = 3*(g:ℤ)-1-((n:ℤ)-1) := by ring
  have h0 : 3*(g:ℤ)-n-1 = 3*(g:ℤ)-1-(n:ℤ) := by ring
  rw [h0,h1] at h
  rw [h1]
  linear_combination twoPointScale g * h

lemma twoPointAugmentedPolynomial_pair (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    twoPointAugmentedPolynomial P g = (1+Z)*twoPointPolynomial P g := by
  ext n
  rw [add_mul, one_mul, coeff_add, coeff_twoPointAugmentedPolynomial,
    coeff_twoPointPolynomial]
  have hh := coeff_X_pow_mul_twoPointPolynomial P g 1 n
  simp only [pow_one, Nat.cast_one] at hh
  rw [hh]
  exact twoPointAugmentedCoefficient_pair P g hg n

/-- Liu--Xu's two-point polynomial identity, derived here from first KdV and string. -/
theorem twoPointPolynomial_differential_recurrence (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    C 2*Z*(1+Z)*derivative (twoPointPolynomial P g) +
      (1+C (3-2*(g:ℝ))*Z)*twoPointPolynomial P g =
        C (4*(g:ℝ))*Z*(1+Z)^3*twoPointPolynomial P (g-1) + (1+Z^3)^g := by
  have ho := twoPointAugmentedPolynomial_differential_identity P g
  have hr := twoPointAugmentedPolynomial_recurrence P (g-1)
  have hgn : g-1+1=g := by omega
  have hgr : ((g-1:ℕ):ℝ)+1 = (g:ℝ) := by exact_mod_cast hgn
  rw [hgn,hgr] at hr
  rw [twoPointAugmentedPolynomial_pair P g (by omega),
    twoPointAugmentedPolynomial_pair P (g-1) (by omega)] at hr
  rw [twoPointAugmentedPolynomial_pair P g (by omega)] at ho
  simp only [twoPointDifferentialOperator, derivative_mul, derivative_add, derivative_one,
    derivative_X, zero_add, one_mul] at ho
  have hp : (1+Z) ≠ 0 := by
    intro hh
    have hh1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hh
    norm_num [Polynomial.coeff_one] at hh1
  apply mul_left_cancel₀ hp
  simp only [map_add,map_mul,map_sub,map_ofNat,C_1] at hr ho ⊢
  linear_combination ho + 2*Z*hr

end WP
