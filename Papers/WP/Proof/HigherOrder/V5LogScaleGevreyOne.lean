import Papers.WP.Proof.Analysis.AllOrderIntegrationScale

/-! The genuine logarithmic matching loss is absorbed with one factorial.
The extra fixed two transport orders cost only a geometric factor in L. -/
noncomputable section
open Set
namespace WP.Analysis.V5
lemma all_order_transport_log_scale_absorption_gevrey_one (C B M h : ℝ) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hh : 1 ≤ h) (L : ℕ) :
    (C*B^(L+2)*((L+2).factorial:ℝ)/h^(L+1))*
      (M+(5/2:ℝ)*((L:ℝ)+1)*Real.log h) ≤
    (32*C*B^2*(M+3))*(32*B)^L*(L.factorial:ℝ)/h^L := by
  have hhp : 0 < h := by linarith
  have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have hlog : Real.log h ≤ h := (Real.log_le_sub_one_of_pos hhp).trans (by linarith)
  have hbr : (M+(5/2:ℝ)*((L:ℝ)+1)*Real.log h)/h ≤ M+3*((L:ℝ)+1) := by
    apply (div_le_iff₀ hhp).2
    have hm := mul_le_mul_of_nonneg_left hh hM
    have ht := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (5/2:ℝ)*((L:ℝ)+1))
    have hx : 0 ≤ ((L:ℝ)+1)*h := by positivity
    nlinarith
  have hp : (((L:ℝ)+1)*((L:ℝ)+2)) ≤ ((L:ℝ)+2)^4 := by
    calc _ ≤ ((L:ℝ)+2)^2 := by nlinarith
         _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)+2) (by norm_num : 2 ≤ 4)
  have hb : M+3*((L:ℝ)+1) ≤ (M+3)*((L:ℝ)+2) := by nlinarith
  have hall : (((L:ℝ)+1)*((L:ℝ)+2))*((M+(5/2:ℝ)*((L:ℝ)+1)*Real.log h)/h) ≤
      32*(M+3)*(32:ℝ)^L := by
    calc _ ≤ (((L:ℝ)+1)*((L:ℝ)+2))*(M+3*((L:ℝ)+1)) := mul_le_mul_of_nonneg_left hbr (mul_nonneg (by positivity) (by positivity))
         _ ≤ ((L:ℝ)+2)^4*((M+3)*((L:ℝ)+2)) := mul_le_mul hp hb (by positivity) (by positivity)
         _ = (M+3)*((L:ℝ)+2)^5 := by ring
         _ ≤ (M+3)*(32*(32:ℝ)^L) := mul_le_mul_of_nonneg_left (order_add_two_fifth_geometric L) (by positivity)
         _ = _ := by ring
  have ht := mul_le_mul_of_nonneg_left hall (by positivity : 0 ≤ C*B^2*B^L*(L.factorial:ℝ)/h^L)
  convert ht using 1
  · rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    simp only [pow_succ]
    field_simp [hhp.ne']; ring
  · rw [mul_pow]
    ring

lemma gevrey_one_cauchy_window (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ c' H : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      ∀ K : ℕ, (K:ℝ) ≤ c'*h → 4*B*((K:ℝ)+1) ≤ h := by
  let c' : ℝ := min c (1/(8*B))
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hcap : 8*B*c' ≤ 1 := by
    have he := (le_div_iff₀ (by positivity : 0 < 8*B)).mp (min_le_right c (1/(8*B)))
    dsimp [c']
    nlinarith
  let H : ℝ := max 1 (8*B)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨c',H,hc',min_le_left _ _,hH,?_⟩
  intro h hh K hK
  have hp : 0 < h := hH.trans_le hh
  have hlarge : 8*B ≤ h := (le_max_right _ _).trans hh
  have ht := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 8*B)
  have ht' := mul_le_mul_of_nonneg_right hcap hp.le
  nlinarith
end WP.Analysis.V5
