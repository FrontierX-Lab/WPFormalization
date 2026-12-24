import Papers.WP.Proof.Marked.CuspPolynomialSeries

/-! Invert a unit-normalized formal series in the cusp-degree filtration. -/

noncomputable section
namespace WP.HigherOrder
open Finset

theorem series_cusp_polynomial_inverse (F : ℕ → Series) (K : ℕ)
    (hUnit : ∀ n, PowerSeries.constantCoeff (F n) = 1)
    (hF : SeriesCuspPolynomialThrough F K) :
    SeriesCuspPolynomialThrough (fun n => (F n)⁻¹) K := by
  classical
  choose q hd he using hF
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst i
      refine ⟨1,by simp,?_⟩
      intro n
      simp only [Polynomial.eval_one,PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_inv,hUnit,inv_one]
    let eligible := fun j : ℕ => j ≤ i ∧ i-j < i
    have hPrev (j : ℕ) (hj : eligible j) :
        ∃ p : Polynomial ℝ, p.natDegree ≤ i-j ∧
          ∀ n : ℕ, p.eval (n:ℝ) = PowerSeries.coeff (i-j) (F n)⁻¹ :=
      ih (i-j) hj.2 (by omega)
    choose p hp hval using hPrev
    let term (j : ℕ) : Polynomial ℝ :=
      if hj : eligible j then -(q j (hj.1.trans hi) * p j hj) else 0
    refine ⟨∑ j ∈ range (i+1), term j,?_,?_⟩
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      by_cases hj : eligible j
      · simp only [term,dite_eq_left hj,Polynomial.natDegree_neg]
        exact Polynomial.natDegree_mul_le.trans ((add_le_add (hd j _) (hp j hj)).trans_eq
          (Nat.add_sub_of_le hj.1))
      · simp only [term,dite_eq_right hj,Polynomial.natDegree_zero,Nat.zero_le]
    · intro n
      rw [Polynomial.eval_finsetSum,PowerSeries.coeff_inv,ite_eq_right h0,hUnit,inv_one,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
      by_cases h : i-j < i
      · have hx : eligible j := ⟨hj',h⟩
        simp only [term,dite_eq_left hx,h,ite_true,Polynomial.eval_neg,Polynomial.eval_mul,
          he,hval,neg_mul,one_mul]
      · have hx : ¬ eligible j := fun h' => h h'.2
        simp only [term,dite_eq_right hx,h,ite_false,Polynomial.eval_zero,mul_zero]

end WP.HigherOrder
