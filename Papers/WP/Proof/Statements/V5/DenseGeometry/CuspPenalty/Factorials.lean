import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.FactorialDefinitions

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.DenseGeometry
namespace FactorialProof

/-- The literal binomial estimate used in the first R.13 inequality. -/
lemma factorial_quotient_le (l a : ℕ) :
    ((l+a).factorial : ℝ)/(l.factorial : ℝ) ≤
      (2 : ℝ)^(l+a)*(a.factorial : ℝ) := by
  have hn : (l+a).factorial ≤ 2^(l+a)*l.factorial*a.factorial := by
    rw [←Nat.add_choose_mul_factorial_mul_factorial l a]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hr : ((l+a).factorial : ℝ) ≤ (2 : ℝ)^(l+a)*(l.factorial : ℝ)*(a.factorial : ℝ) := by
    exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<l.factorial)).2
  calc
    _ ≤ (2 : ℝ)^(l+a)*(l.factorial : ℝ)*(a.factorial : ℝ) := hr
    _ = _ := by ring

lemma first_bound (l q H w : ℕ) (hq : 2≤q) :
    cuspPenaltyFactorialRatio l q H w ≤
      (2 : ℝ)^(l+q-2)*((q-2).factorial : ℝ)*
        ((H+2-q-w).factorial : ℝ)/(H.factorial : ℝ) := by
  have hi : l+q-2=l+(q-2) := by omega
  unfold cuspPenaltyFactorialRatio
  rw [hi]
  calc
    _ = (((l+(q-2)).factorial : ℝ)/(l.factorial : ℝ))*
        (((H+2-q-w).factorial : ℝ)/(H.factorial : ℝ)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ ((2 : ℝ)^(l+(q-2))*((q-2).factorial : ℝ))*
        (((H+2-q-w).factorial : ℝ)/(H.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (factorial_quotient_le l (q-2)) (by positivity)
    _ = _ := by ring

/-- The two remaining factorial indices sum to H-w, hence at most H.
Every natural subtraction remains literal, under the original hypotheses. -/
lemma second_bound (l q H w : ℕ) (hq : 2≤q) (hw : 1≤w) (h : q+w≤H+2) :
    (2 : ℝ)^(l+q-2)*((q-2).factorial : ℝ)*
      ((H+2-q-w).factorial : ℝ)/(H.factorial : ℝ) ≤ (2 : ℝ)^(l+q-2) := by
  have hs : (q-2)+(H+2-q-w)≤H := by omega
  have hn : (q-2).factorial*(H+2-q-w).factorial ≤ H.factorial :=
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans
      (Nat.factorial_le hs)
  have hr : ((q-2).factorial : ℝ)*((H+2-q-w).factorial : ℝ) ≤ (H.factorial : ℝ) := by
    exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<H.factorial)).2
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ)≤(2 : ℝ)^(l+q-2))

lemma q_one (l H : ℕ) (hl : 2≤l) : cuspPenaltyFactorialRatio l 1 H 1=1/(l : ℝ) := by
  have hf : (l.factorial : ℝ)=(l : ℝ)*((l-1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : l≠0)).symm
  unfold cuspPenaltyFactorialRatio
  rw [show l+1-2=l-1 by omega,show H+2-1-1=H by omega,hf]
  field_simp

end FactorialProof

/-- EXACT original full R.13 statement, including Gamma identities,
both successive bounds and the exceptional q=1 equality. -/
theorem cusp_penalty_factorials_proved :
    (∀ l q H w : ℕ, 2 ≤ q → 1 ≤ w → 3 ≤ l + q → q + w ≤ H + 2 →
      (Real.Gamma ((l + q - 2 : ℕ) + 1 : ℝ) *
          Real.Gamma ((H + 2 - q - w : ℕ) + 1 : ℝ) /
          ((l.factorial : ℝ) * Real.Gamma ((H : ℝ) + 1)) =
        cuspPenaltyFactorialRatio l q H w) ∧
      cuspPenaltyFactorialRatio l q H w ≤
        (2 : ℝ) ^ (l + q - 2) * ((q - 2).factorial : ℝ) *
          ((H + 2 - q - w).factorial : ℝ) / (H.factorial : ℝ) ∧
      (2 : ℝ) ^ (l + q - 2) * ((q - 2).factorial : ℝ) *
          ((H + 2 - q - w).factorial : ℝ) / (H.factorial : ℝ) ≤
        (2 : ℝ) ^ (l + q - 2)) ∧
    (∀ l H : ℕ, 2 ≤ l → cuspPenaltyFactorialRatio l 1 H 1 = 1 / (l : ℝ)) := by
  constructor
  · intro l q H w hq hw _hlq hsum
    refine ⟨?_,FactorialProof.first_bound l q H w hq,FactorialProof.second_bound l q H w hq hw hsum⟩
    simp only [Real.Gamma_nat_eq_factorial,cuspPenaltyFactorialRatio]
  · exact FactorialProof.q_one

end WP.V5.DenseGeometry
