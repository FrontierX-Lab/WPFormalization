import Papers.WP.Proof.Marked.SharpHandleAlgebra
import Papers.WP.Proof.Marked.SharpMergerRemainder
import Papers.WP.Proof.Marked.SharpSeparatingLow

/-! Geometric majorants preserving a single exponential in the order. -/

noncomputable section
namespace WP.HigherOrder.V5
open Finset

lemma sharp_geometric_prefix_le_two (a : ℝ) (ha : 0 ≤ a) (h : a ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ range n, a^i ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',pow_zero,← mul_sum]
    have hh := mul_le_mul_of_nonneg_left ih ha
    linarith

lemma sharp_geometric_mixed_prefix (b Q : ℝ) (hb : 0 ≤ b) (hQ : 0 < Q)
    (h : 2*b ≤ Q) (n : ℕ) :
    ∑ i ∈ range (n+1), b^i*Q^(n-i) ≤ 2*Q^n := by
  have he : (b/Q) ≤ (1:ℝ)/2 := (div_le_iff₀ hQ).mpr (by linarith)
  have hh := sharp_geometric_prefix_le_two (b/Q) (div_nonneg hb hQ.le) he (n+1)
  have ht := mul_le_mul_of_nonneg_right hh (pow_nonneg hQ.le n)
  rw [sum_mul] at ht
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
  intro i hi
  have hni : i ≤ n := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  symm
  calc
    _ = b^i/Q^i*(Q^(n-i)*Q^i) := by rw [div_pow,← pow_add,Nat.sub_add_cancel hni]
    _ = _ := by field_simp

lemma sharp_power_prefix_le_last (Q : ℝ) (hQ : 2 ≤ Q) (n : ℕ) :
    ∑ i ∈ range n, Q^i ≤ Q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_left hQ (pow_nonneg (by linarith : 0 ≤ Q) n)
    linarith

lemma sharp_profile_convolution_bound (C b Q : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hQ : 0 < Q) (h : 2*b ≤ Q) (n : ℕ) :
    sharpCoefficientConvolution (fun i => C*b^i) (fun i => Q^i) n ≤ 2*C*Q^n := by
  unfold sharpCoefficientConvolution
  calc
    _ = C*(∑ i ∈ range (n+1), b^i*Q^(n-i)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left (sharp_geometric_mixed_prefix b Q hb hQ h n) hC
      linarith only [hx]

lemma sharp_profile_index_budget (C b Q : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hQ : 2 ≤ Q) (h : 2*b ≤ Q) (n : ℕ) :
    (C*b^n + (∑ i ∈ range n, C*b^i*Q^(n-i)) +
      ∑ i ∈ range n, sharpCoefficientConvolution (fun i => C*b^i) (fun i => Q^i) i) ≤
      5*C*Q^n := by
  have hq : 0 < Q := by linarith
  have hbr : b ≤ Q := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbr n) hC
  have h₂ : ∑ i ∈ range n, C*b^i*Q^(n-i) ≤ 2*C*Q^n := by
    have he : (∑ i ∈ range n, b^i*Q^(n-i)) ≤ 2*Q^n := by
      have hx := sharp_geometric_mixed_prefix b Q hb hq h n
      rw [sum_range_succ] at hx
      have hnn : 0 ≤ b^n*Q^(n-n) := by positivity
      linarith only [hx,hnn]
    calc
      _ = C*(∑ i ∈ range n, b^i*Q^(n-i)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        have hx := mul_le_mul_of_nonneg_left he hC
        linarith only [hx]
  have h₃ : ∑ i ∈ range n, sharpCoefficientConvolution (fun i => C*b^i) (fun i => Q^i) i ≤
      2*C*Q^n := by
    calc
      _ ≤ ∑ i ∈ range n, 2*C*Q^i :=
        sum_le_sum fun i _ => sharp_profile_convolution_bound C b Q hC hb hq h i
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sharp_power_prefix_le_last Q hQ n) (by positivity)
  linarith only [h₁,h₂,h₃]

lemma sharp_profile_loss_one_budget (C b Q : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hQ : 2 ≤ Q) (h : 2*b ≤ Q) (n : ℕ) :
    (∑ i ∈ range n, sharpLossOneCoefficientBudget
      (sharpCoefficientConvolution (fun j => C*b^j) (fun j => Q^j)) i*(C*b^(n-i))) ≤
      8*C^2*Q^n := by
  have hq : 0 < Q := by linarith
  have hloss (i : ℕ) : sharpLossOneCoefficientBudget
      (sharpCoefficientConvolution (fun j => C*b^j) (fun j => Q^j)) i ≤ 4*C*Q^i := by
    unfold sharpLossOneCoefficientBudget
    calc
      _ ≤ ∑ j ∈ range (i+1), 2*C*Q^j := by
        apply sum_le_sum
        intro j _
        have hnn := sharpCoefficientConvolution_nonneg (fun j => C*b^j) (fun j => Q^j)
          (by intro; positivity) (by intro; positivity) j
        have hfact : (1:ℝ) ≤ (i-j).factorial := by exact_mod_cast Nat.factorial_pos (i-j)
        exact (div_le_self hnn hfact).trans (sharp_profile_convolution_bound C b Q hC hb hq h j)
      _ ≤ _ := by
        rw [← mul_sum,sum_range_succ]
        have hx := mul_le_mul_of_nonneg_left
          (sharp_power_prefix_le_last Q hQ i) (show 0 ≤ 2*C by positivity)
        linarith only [hx]
  have hsum : ∑ i ∈ range n, Q^i*b^(n-i) ≤ 2*Q^n := by
    have ht := sharp_geometric_mixed_prefix b Q hb hq h n
    have hrev : (∑ i ∈ range (n+1), Q^i*b^(n-i)) =
        ∑ i ∈ range (n+1), b^i*Q^(n-i) := by
      rw [← sum_range_reflect (fun i => b^i*Q^(n-i)) (n+1)]
      apply sum_congr rfl
      intro i hi
      have hii : i ≤ n := by simpa only [mem_range,Nat.lt_succ_iff] using hi
      rw [show n+1-1-i=n-i by omega,show n-(n-i)=i by omega,mul_comm]
    have hx : (∑ i ∈ range n, Q^i*b^(n-i)) ≤ ∑ i ∈ range (n+1), Q^i*b^(n-i) := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
    exact hx.trans (hrev.trans_le ht)
  calc
    _ ≤ ∑ i ∈ range n, (4*C*Q^i)*(C*b^(n-i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hloss i) (by positivity)
    _ = (4*C^2)*(∑ i ∈ range n, Q^i*b^(n-i)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4*C^2 by positivity)
      linarith only [hx]

lemma sharp_separating_profile_budget_geom (b Q : ℝ) (hb : 0 ≤ b)
    (hQ : 2 ≤ Q) (h : 2*b ≤ Q) (n : ℕ) :
    separatingProfileErrorBudget b (fun i => Q^i) (fun i => Q^i) n ≤ 5*Q^n := by
  have hq : 0 < Q := by linarith
  have hbr : b ≤ Q := by linarith
  have hs : ∑ i ∈ range n, b^i*Q^(n-i) ≤ 2*Q^n := by
    have hx := sharp_geometric_mixed_prefix b Q hb hq h n
    rw [sum_range_succ] at hx
    have hnn : 0 ≤ b^n*Q^(n-n) := by positivity
    linarith only [hx,hnn]
  unfold separatingProfileErrorBudget
  calc
    _ ≤ Q^n + ∑ i ∈ range n, b^i*(2*Q^(n-i)) := by
      apply add_le_add (pow_le_pow_left₀ hb hbr n)
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
      have hx := sharp_power_prefix_le_last Q hQ (n-i)
      linarith only [hx]
    _ ≤ _ := by
      have he : (∑ i ∈ range n, b^i*(2*Q^(n-i))) = 2*∑ i ∈ range n, b^i*Q^(n-i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [he]
      linarith only [hs]

lemma sharp_retained_profile_budget_geom (D b Q : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hQ : 2 ≤ Q) (hQD : 2*D ≤ Q) (hQb : 2*b ≤ Q) (n : ℕ) :
    (∑ r ∈ range (n+1), if 2 ≤ r then
      D^r*separatingProfileErrorBudget b (fun i => Q^i) (fun i => Q^i) (n+1-r) else 0) ≤
      10*D*Q^n := by
  have hq : 0 < Q := by linarith
  calc
    _ ≤ ∑ r ∈ range (n+1), if 1 ≤ r then 5*(D^r*Q^(n+1-r)) else 0 := by
      apply sum_le_sum
      intro r _
      split_ifs with h₁ h₂
      · have he := mul_le_mul_of_nonneg_left
          (sharp_separating_profile_budget_geom b Q hb hQ hQb (n+1-r)) (pow_nonneg hD r)
        linarith only [he]
      · omega
      · positivity
      · exact le_rfl
    _ = 5*D*(∑ r ∈ range n, D^r*Q^(n-r)) := by
      rw [sum_range_succ',mul_sum]
      simp only [show ¬ 1 ≤ (0:ℕ) by omega,ite_false,add_zero,Nat.le_add_left,ite_true,
        Nat.add_sub_add_right,pow_succ]
      exact sum_congr rfl fun r _ => by ring
    _ ≤ _ := by
      have hs := sharp_geometric_mixed_prefix D Q hD hq hQD n
      rw [sum_range_succ] at hs
      have hnn : 0 ≤ D^n*Q^(n-n) := by positivity
      have h' : (∑ r ∈ range n, D^r*Q^(n-r)) ≤ 2*Q^n := by linarith only [hs,hnn]
      have hw := mul_le_mul_of_nonneg_left h' (show 0 ≤ 5*D by positivity)
      linarith only [hw]

end WP.HigherOrder.V5
