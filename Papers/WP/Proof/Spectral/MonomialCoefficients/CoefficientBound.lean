import Papers.WP.Proof.Spectral.MonomialCoefficients.AffineTaylor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.MonomialCoefficients
open Set Polynomial

lemma polynomial_zero_of_zero_unit_bound (q : ℝ[X])
    (hbound : ∀ x ∈ Icc (0:ℝ) 1, |q.eval x| ≤ 0) : q = 0 := by
  apply q.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite (by norm_num : (0:ℝ) < 1)).mono
  intro x hx
  exact abs_eq_zero.mp (le_antisymm (hbound x hx) (abs_nonneg _))

/-- Actual finite coefficient sum with an arbitrary nonnegative upper
bound. M=0 is proved by the polynomial's actual infinite zero set. -/
lemma coefficient_sum_le_chebyshev (q : ℝ[X]) (n : ℕ) (hq : q.natDegree ≤ n)
    (M : ℝ) (hbound : ∀ x ∈ Icc (0:ℝ) 1, |q.eval x| ≤ M) :
    (∑ k ∈ Finset.range (n+1), |q.coeff k|) ≤ M*(Polynomial.Chebyshev.T ℝ n).eval 3 := by
  have hM : 0 ≤ M := (abs_nonneg (q.eval 0)).trans (hbound 0 ⟨le_rfl,by norm_num⟩)
  by_cases hz : M = 0
  · have hq0 := polynomial_zero_of_zero_unit_bound q (by simpa only [hz] using hbound)
    simp [hz,hq0]
  · have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hz)
    let p : ℝ[X] := M⁻¹ • q
    have hpdeg : p.natDegree ≤ n := (natDegree_smul_le M⁻¹ q).trans hq
    have hpbound : ∀ x ∈ Icc (0:ℝ) 1, |p.eval x| ≤ 1 := by
      intro x hx
      simp only [p,eval_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hMp)]
      calc
        M⁻¹*|q.eval x| ≤ M⁻¹*M := mul_le_mul_of_nonneg_left (hbound x hx) (inv_nonneg.mpr hM)
        _ = 1 := inv_mul_cancel₀ hz
    have hp := unit_interval_coefficient_sum p n hpdeg hpbound
    have hsum : (∑ k ∈ Finset.range (n+1), |q.coeff k|) =
        M*(∑ k ∈ Finset.range (n+1), |p.coeff k|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [p,coeff_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hMp)]
      rw [←mul_assoc,mul_inv_cancel₀ hz,one_mul]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hp hM

lemma chebyshev_three_le_six_pow (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval 3 ≤ (6:ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n hn hn1 =>
    have hpos : 0 ≤ (Polynomial.Chebyshev.T ℝ n).eval 3 :=
      (by norm_num : (0:ℝ) ≤ 1).trans (Polynomial.Chebyshev.one_le_eval_T_real (n:ℤ) (by norm_num))
    have hr := Polynomial.Chebyshev.T_add_two ℝ (n:ℤ)
    have he := congrArg (fun p : ℝ[X] => p.eval 3) hr
    norm_cast at he
    simp only [eval_sub,eval_mul,eval_ofNat,eval_X] at he
    rw [he]
    calc
      2*3*(Polynomial.Chebyshev.T ℝ (n+1)).eval 3-(Polynomial.Chebyshev.T ℝ n).eval 3 ≤
          6*(Polynomial.Chebyshev.T ℝ (n+1)).eval 3 := by linarith
      _ ≤ 6*(6:ℝ)^(n+1) := mul_le_mul_of_nonneg_left hn1 (by norm_num)
      _ = (6:ℝ)^(n+2) := by rw [pow_succ];ring

lemma coefficient_sum_le_six_pow (q : ℝ[X]) (n : ℕ) (hq : q.natDegree ≤ n)
    (M : ℝ) (hbound : ∀ x ∈ Icc (0:ℝ) 1, |q.eval x| ≤ M) :
    (∑ k ∈ Finset.range (n+1), |q.coeff k|) ≤ (6:ℝ)^n*M := by
  have hM : 0 ≤ M := (abs_nonneg (q.eval 0)).trans (hbound 0 ⟨le_rfl,by norm_num⟩)
  exact (coefficient_sum_le_chebyshev q n hq M hbound).trans
    (by simpa only [mul_comm M] using mul_le_mul_of_nonneg_left (chebyshev_three_le_six_pow n) hM)

/-- Exact original coefficient shift, valid even at Q=0. -/
lemma positive_coefficient_sum_eq_divX (p : ℝ[X]) (Q : ℕ) :
    (∑ j ∈ Finset.Icc 1 Q, |p.coeff j|) =
      ∑ k ∈ Finset.range Q, |p.divX.coeff k| := by
  have he : Finset.Icc 1 Q = Finset.Ico 1 (Q+1) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_divX,Nat.add_comm 1 k]

#print axioms polynomial_zero_of_zero_unit_bound
#print axioms coefficient_sum_le_chebyshev
#print axioms chebyshev_three_le_six_pow
#print axioms coefficient_sum_le_six_pow
#print axioms positive_coefficient_sum_eq_divX
end WP.V5.Spectral.MonomialCoefficients
