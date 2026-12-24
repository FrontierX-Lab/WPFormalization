import Papers.WP.Proof.HigherOrder.ShiftRemainder
import Papers.WP.Proof.Marked.CuspPolynomialBinomial

/-! Degree in the number of extra cusps for formal-series multiplication and
the affine inverse-complexity change. -/

noncomputable section
namespace WP.HigherOrder
open Finset

/-- Up to the stated order, each formal coefficient is a polynomial in the
number of anonymous markings with degree bounded by the coefficient order. -/
def SeriesCuspPolynomialThrough (F : ℕ → Series) (K : ℕ) : Prop :=
  ∀ i ≤ K, ∃ q : Polynomial ℝ, q.natDegree ≤ i ∧
    ∀ n : ℕ, q.eval (n:ℝ) = PowerSeries.coeff i (F n)

theorem series_cusp_polynomial_mul (F G : ℕ → Series) (K : ℕ)
    (hF : SeriesCuspPolynomialThrough F K) (hG : SeriesCuspPolynomialThrough G K) :
    SeriesCuspPolynomialThrough (fun n => F n * G n) K := by
  classical
  choose Fq hFd hFv using hF
  choose Gq hGd hGv using hG
  intro i hi
  let term (j : ℕ) : Polynomial ℝ :=
    if hj : j ≤ i then Fq j (hj.trans hi) * Gq (i-j) (by omega) else 0
  refine ⟨∑ j ∈ range (i+1), term j,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have h : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [term,dite_eq_left h]
    exact Polynomial.natDegree_mul_le.trans ((add_le_add (hFd j _) (hGd (i-j) _)).trans_eq
      (Nat.add_sub_of_le h))
  · intro n
    rw [Polynomial.eval_finsetSum,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro j hj
    have h : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [term,dite_eq_left h,Polynomial.eval_mul,hFv,hGv]

private theorem inverse_linear_pow_coeff_all (c : ℝ) (i k : ℕ) :
    PowerSeries.coeff k (((1-PowerSeries.C c*PowerSeries.X : Series)⁻¹)^i) =
      (Nat.choose (i+k-1) k:ℝ)*c^k := by
  by_cases hi : 1 ≤ i
  · exact inverse_linear_pow_coeff c i k hi
  · have h : i = 0 := by omega
    subst i
    by_cases hk : k = 0
    · subst k
      simp
    · have hchoose : (k-1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [pow_zero,PowerSeries.coeff_one,zero_add,ite_eq_right hk,hchoose,Nat.cast_zero,zero_mul]

/-- An affine shift in the reciprocal variable spends one degree in the cusp
count for each increase in the power-series index. -/
theorem series_cusp_polynomial_affine_shift (F : ℕ → Series) (K : ℕ) (a b : ℝ)
    (hF : SeriesCuspPolynomialThrough F K) :
    SeriesCuspPolynomialThrough (fun n => complexityShift (a+b*n) (F n)) K := by
  classical
  choose q hqd hqv using hF
  intro i hi
  let A : Polynomial ℝ := Polynomial.C a+Polynomial.C b*Polynomial.X
  have hA : A.natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hEval (n : ℕ) : A.eval (n:ℝ) = a+b*n := by
    simp only [A,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  let term (j : ℕ) : Polynomial ℝ :=
    if hj : j ≤ i then q j (hj.trans hi) * (Polynomial.C (Nat.choose (i-1) (i-j):ℝ) * A^(i-j))
    else 0
  refine ⟨∑ j ∈ range (i+1), term j,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [term,dite_eq_left hj']
    have hPow : (A^(i-j)).natDegree ≤ i-j := by
      apply Polynomial.natDegree_pow_le.trans
      calc
        _ ≤ (i-j)*1 := Nat.mul_le_mul_left _ hA
        _ = _ := Nat.mul_one _
    have hProd : (Polynomial.C (Nat.choose (i-1) (i-j):ℝ)*A^(i-j)).natDegree ≤ i-j :=
      Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using hPow)
    exact Polynomial.natDegree_mul_le.trans ((add_le_add (hqd j _) hProd).trans_eq
      (Nat.add_sub_of_le hj'))
  · intro n
    rw [Polynomial.eval_finsetSum,complexityShift_coeff_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [term,dite_eq_left hj',Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hEval,hqv]
    rw [inverse_linear_pow_coeff_all,Nat.add_sub_of_le hj']

end WP.HigherOrder
