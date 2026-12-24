import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelUnitBound

noncomputable section
set_option maxHeartbeats 1000000
namespace WP.Analysis.PainleveBorel

lemma coefficient_nonpos (n : ℕ) : coefficient n ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hfirst : (n:ℚ)/(n+1)*coefficient (n-1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (ih (n-1) (by omega))
      have hsum : 0≤∑ j∈Finset.range (n+1), coefficient j*coefficient (n-j)*betaWeight n j := by
        apply Finset.sum_nonneg
        intro j hj
        have hjn := Finset.mem_range.mp hj
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (ih j (by omega))
          (ih (n-j) (by omega))) (betaWeight_nonneg n j)
      rw [coefficient_recursion, coefficientStep]
      split_ifs <;> linarith

lemma coefficient_even_zero (n : ℕ) (hn : n%2=0) : coefficient n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hn2 : n≠2 := by omega
      have hz : coefficient (n-1)=0 := ih (n-1) (by omega) (by omega)
      have hsum : (∑ j∈Finset.range (n+1), coefficient j*coefficient (n-j)*betaWeight n j)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjn := Finset.mem_range.mp hj
        by_cases hje : j%2=0
        · rw [ih j (by omega) hje]; simp
        · rw [ih (n-j) (by omega) (by omega)]; simp
      rw [coefficient_recursion, coefficientStep, hz, hsum]
      simp [hn2]

lemma coefficient_linear_upper (n : ℕ) :
    coefficient (n+1) ≤ (n:ℚ)/(n+1)*coefficient (n-1) := by
  have hsum : 0≤∑ j∈Finset.range (n+1), coefficient j*coefficient (n-j)*betaWeight n j := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (coefficient_nonpos _)
      (coefficient_nonpos _)) (betaWeight_nonneg n j)
  rw [coefficient_recursion, coefficientStep]
  split_ifs <;> linarith

lemma coefficient_odd_lower (m : ℕ) :
    (196/1875:ℚ)/(m+1) ≤ -coefficient (2*m+3) := by
  induction m with
  | zero => norm_num [coefficient_initial.2.2]
  | succ m ih =>
    have hle := coefficient_linear_upper (2*m+4)
    rw [show 2*m+4-1=2*m+3 by omega] at hle
    push_cast at hle
    simp only [show 2*(m:ℚ)+4+1=2*m+5 by ring] at hle
    have hratio : 0≤((2*(m:ℚ)+4)/(2*m+5)) := by positivity
    have hmain := mul_le_mul_of_nonneg_left ih hratio
    have hnumeric : (196/1875:ℚ)/(m+2) ≤
        ((2*(m:ℚ)+4)/(2*m+5))*((196/1875:ℚ)/(m+1)) := by
      have h0 : (0:ℚ) < m+2 := by positivity
      have h1 : (0:ℚ)<(2*m+5)*(m+1) := by positivity
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ h0 h1).mpr
      nlinarith [sq_nonneg (m:ℚ)]
    have he : 2*(m+1)+3=2*m+4+1 := by omega
    rw [he]
    push_cast
    simp only [show (m:ℚ)+1+1=(m:ℚ)+2 by ring]
    linarith

end WP.Analysis.PainleveBorel
