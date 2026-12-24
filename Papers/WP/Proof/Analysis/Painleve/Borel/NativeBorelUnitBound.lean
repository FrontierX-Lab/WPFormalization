import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelCoefficients

/-! A uniform coefficient bound up to the first native singularities at ±1. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace WP.Analysis.PainleveBorel

lemma nat_le_choose_interior (n j : ℕ) (hj : 0<j) (hjn : j<n) : n≤n.choose j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases hj0 : j=0
      · subst j; simp
      · have hjpos : 0<j := by omega
        have hjlt : j<n := by omega
        have hc := ih j hjpos hjlt
        have hc' := Nat.choose_pos (by omega : j+1≤n)
        rw [Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        omega

lemma betaWeight_eq_inverse_choose (n j : ℕ) (hj : j≤n) :
    betaWeight n j = 1/(((n:ℚ)+1)*(n.choose j:ℚ)) := by
  have hc : (n.choose j:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hf : (n.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : (n.choose j:ℚ)*(j.factorial:ℚ)*(n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold betaWeight
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  nlinarith [he]

lemma betaWeight_interior_le (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    betaWeight n j ≤ 1/((n:ℚ)*((n:ℚ)+1)) := by
  rw [betaWeight_eq_inverse_choose n j (by omega)]
  apply one_div_le_one_div_of_le
  · have hn : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
    positivity
  · have hc : (n:ℚ)≤n.choose j := by exact_mod_cast nat_le_choose_interior n j hj hjn
    nlinarith

lemma coefficient_uniform_bound (n : ℕ) : |coefficient n| ≤ 1 := by
  have htriangle (a b : ℚ) : |a-b| ≤ |a|+|b| := abs_sub a b
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases hn0 : n=0
      · subst n; norm_num [coefficient_initial.1]
      by_cases hn2 : n=2
      · subst n; norm_num [coefficient_initial.2.2]
      have hn : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
      have hfirst : |(n:ℚ)/(n+1)*coefficient (n-1)| ≤ (n:ℚ)/(n+1) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0≤(n:ℚ)/(n+1))]
        simpa using mul_le_mul_of_nonneg_left (ih (n-1) (by omega)) (by positivity : 0≤(n:ℚ)/(n+1))
      have hterm (j : ℕ) (hj : j∈Finset.range (n+1)) :
          |coefficient j*coefficient (n-j)*betaWeight n j| ≤ 1/((n:ℚ)*(n+1)) := by
        have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        by_cases hj0 : j=0
        · subst j; simp; positivity
        by_cases hje : j=n
        · subst j; simp; positivity
        rw [abs_mul, abs_mul, abs_of_nonneg (betaWeight_nonneg n j)]
        calc
          _ ≤ (1*1)*betaWeight n j := mul_le_mul_of_nonneg_right
            (mul_le_mul (ih j (by omega)) (ih (n-j) (by omega)) (abs_nonneg _) (by norm_num))
            (betaWeight_nonneg n j)
          _ ≤ _ := by simpa using betaWeight_interior_le n j (by omega) (by omega)
      have hsum : |∑ j∈Finset.range (n+1), coefficient j*coefficient (n-j)*betaWeight n j| ≤ 1/(n:ℚ) := by
        calc
          _ ≤ ∑ j∈Finset.range (n+1), |coefficient j*coefficient (n-j)*betaWeight n j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j∈Finset.range (n+1), 1/((n:ℚ)*(n+1)) := Finset.sum_le_sum hterm
          _ = _ := by simp; field_simp
      rw [coefficient_recursion, coefficientStep, ite_eq_right_iff.mpr (fun h => (hn2 h).elim), sub_zero]
      calc
        _ ≤ |(n:ℚ)/(n+1)*coefficient (n-1)|+
          |(1/2:ℚ)*∑ j∈Finset.range (n+1), coefficient j*coefficient (n-j)*betaWeight n j| := htriangle _ _
        _ ≤ (n:ℚ)/(n+1)+(1/2)*(1/n) := by
          apply add_le_add hfirst
          rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℚ)≤1/2)]
          exact mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ ≤ 1 := by
          have hn1 : (1:ℚ)≤n := by exact_mod_cast (by omega : 1≤n)
          have hcomp : 1/(2*(n:ℚ))≤1/(n+1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          calc
            _ = (n:ℚ)/(n+1)+1/(2*n) := by ring
            _ ≤ (n:ℚ)/(n+1)+1/(n+1) := add_le_add le_rfl hcomp
            _ = 1 := by field_simp

end WP.Analysis.PainleveBorel
