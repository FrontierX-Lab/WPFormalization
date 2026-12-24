import Papers.WP.Proof.Marked.CuspPolynomialBinomial

/-! Discrete integration of a real polynomial in the number of marked points. -/

noncomputable section
namespace WP.HigherOrder
open Polynomial

private lemma primitive_choose_degree (n : ℕ) :
    (cuspChoosePolynomial n).natDegree = n := by
  rw [cuspChoosePolynomial, natDegree_C_mul (by positivity), descPochhammer_natDegree]

private lemma primitive_choose_difference (a : ℝ) (d n : ℕ) :
    (C (a * d.factorial) * cuspChoosePolynomial (d+1)).eval ((n+1 : ℕ) : ℝ) -
    (C (a * d.factorial) * cuspChoosePolynomial (d+1)).eval (n:ℝ) =
      (C a * descPochhammer ℝ d).eval (n:ℝ) := by
  rw [eval_mul, eval_C, eval_mul, eval_C, eval_mul, eval_C,
    cuspChoosePolynomial_eval_nat, cuspChoosePolynomial_eval_nat,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_succ_succ, Nat.cast_mul, Nat.cast_add]
  ring

private theorem primitive_at_degree (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d+1 ∧ (p.coeff d ≠ 0 → q.natDegree = d+1) ∧
      ∀ n : ℕ, q.eval ((n+1:ℕ):ℝ) - q.eval (n:ℝ) = p.eval (n:ℝ) := by
  induction d generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    refine ⟨C (p.coeff 0) * X, ?_, ?_, ?_⟩
    · exact natDegree_mul_le.trans (by simp)
    · intro h
      rw [natDegree_C_mul h, natDegree_X]
    · intro n
      rw [eval_mul, eval_mul, eval_X, eval_X, eval_C, eval_C, Nat.cast_add, Nat.cast_one]
      conv_rhs => rw [he, eval_C]
      ring
  | succ d ih =>
    let a := p.coeff (d+1)
    let r := p - C a * descPochhammer ℝ (d+1)
    have hr : r.natDegree ≤ d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      change (p - C a * descPochhammer ℝ (d+1)).coeff n = 0
      rw [coeff_sub, coeff_C_mul]
      by_cases h : n = d + 1
      · subst n
        have hm := (monic_descPochhammer ℝ (d+1)).coeff_natDegree
        rw [descPochhammer_natDegree] at hm
        rw [hm, mul_one]
        exact sub_self _
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n),
          coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega),
          mul_zero, sub_zero]
    obtain ⟨q,hq,_,he⟩ := ih r hr
    let t := C (a * ((d+1).factorial : ℝ)) * cuspChoosePolynomial (d+1+1)
    refine ⟨t+q, ?_, ?_, ?_⟩
    · exact (natDegree_add_le t q).trans (max_le
        (natDegree_mul_le.trans (by rw [natDegree_C,zero_add,primitive_choose_degree]))
        (by omega))
    · intro h
      have ht : t.natDegree = d+1+1 := by
        unfold t a
        rw [natDegree_C_mul
          (mul_ne_zero h (by positivity)), primitive_choose_degree]
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega : q.natDegree < t.natDegree), ht]
    · intro n
      have ht : t.eval ((n+1:ℕ):ℝ) - t.eval (n:ℝ) =
          (C a * descPochhammer ℝ (d+1)).eval (n:ℝ) :=
        primitive_choose_difference a (d+1) n
      have h := he n
      dsimp only [r] at h
      rw [eval_sub] at h
      rw [eval_add,eval_add]
      linarith only [h,ht]

theorem polynomial_sequence_of_exact_difference (f : ℕ → ℝ) (p : Polynomial ℝ) (hp : p ≠ 0)
    (hf : ∀ n, f (n + 1) - f n = p.eval (n : ℝ)) :
    ∃ q : Polynomial ℝ, q.natDegree = p.natDegree + 1 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = f n := by
  obtain ⟨q,_,hd,he⟩ := primitive_at_degree p p.natDegree le_rfl
  refine ⟨q+C (f 0-q.eval 0), ?_, ?_⟩
  · rw [natDegree_add_C]
    exact hd (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  · intro n
    simp only [eval_add,eval_C]
    induction n with
    | zero => simp
    | succ n ih => linarith only [hf n,he n,ih]

end WP.HigherOrder
