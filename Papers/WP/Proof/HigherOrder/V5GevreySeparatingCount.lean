import Papers.WP.Proof.HigherOrder.V5GevreyPathWeights
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false

/-! V5 C1(ii): the genuine bounded component has a parent-degree-independent node range. -/
noncomputable section
namespace WP.HigherOrder.V5

lemma factorial_tail_le_power {r s : ℕ} (hs : s ≤ r) :
    r.factorial ≤ s.factorial * r ^ (r - s) := by
  have he : s + (r - s) = r := Nat.add_sub_of_le hs
  calc
    r.factorial = (s + (r - s)).factorial := congrArg Nat.factorial he.symm
    _ = s.factorial * (s + 1).ascFactorial (r - s) :=
      (Nat.factorial_mul_ascFactorial s (r - s)).symm
    _ ≤ s.factorial * (s + (r - s)) ^ (r - s) :=
      Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add s (r - s))
    _ = _ := by rw [he]

lemma choose_factorial_degree_budget (p r s : ℕ) (hs : s ≤ r) :
    (p - 1).choose s * r.factorial ≤ (p + r) ^ r := by
  have hc : (p - 1).choose s * s.factorial ≤ p ^ s := by
    calc
      _ = (p - 1).descFactorial s := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_comm _ _
      _ ≤ (p - 1) ^ s := (p - 1).descFactorial_le_pow s
      _ ≤ p ^ s := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  calc
    _ ≤ (p - 1).choose s * (s.factorial * r ^ (r - s)) :=
      Nat.mul_le_mul_left _ (factorial_tail_le_power hs)
    _ = ((p - 1).choose s * s.factorial) * r ^ (r - s) := by ring
    _ ≤ p ^ s * r ^ (r - s) := Nat.mul_le_mul_right _ hc
    _ ≤ (p + r) ^ s * (p + r) ^ (r - s) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hs]

lemma node_count_le_three_pow (r : ℕ) : 2 * r + 1 ≤ 3 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    calc
      2 * (r + 1) + 1 ≤ 3 * (2 * r + 1) := by omega
      _ ≤ 3 * 3 ^ r := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (r + 1) := by rw [pow_succ]; ring

/-- The label subsets, node choices and bounded factorial spend only r parent weights. -/
lemma separating_label_node_factorial_budget (p r s : ℕ) (hs : s ≤ r) :
    (p - 1).choose s * (2 * r + 1) * (r - 2).factorial ≤ (3 * (p + r)) ^ r := by
  calc
    _ = (2 * r + 1) * ((p - 1).choose s * (r - 2).factorial) := by ring
    _ ≤ 3 ^ r * ((p - 1).choose s * r.factorial) := Nat.mul_le_mul
      (node_count_le_three_pow r) (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.sub_le _ _)))
    _ ≤ 3 ^ r * (p + r) ^ r := Nat.mul_le_mul_left _ (choose_factorial_degree_budget p r s hs)
    _ = _ := (mul_pow _ _ _).symm

lemma separating_label_node_gamma_budget (p r s : ℕ) (hr : 2 ≤ r) (hs : s ≤ r) :
    ((p - 1).choose s : ℝ) * (2 * (r : ℝ) + 1) * Real.Gamma ((r - 1 : ℕ) : ℝ) ≤
      (3 * ((p : ℝ) + r)) ^ r := by
  have hΓ : Real.Gamma ((r - 1 : ℕ) : ℝ) = ((r - 2).factorial : ℝ) := by
    have hr' : r - 1 = (r - 2) + 1 := by omega
    rw [hr', Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hΓ]
  exact_mod_cast separating_label_node_factorial_budget p r s hs

lemma kdv_label_gamma_budget (p r s : ℕ) (hr : 1 ≤ r) (hs : s ≤ r) :
    ((p - 2).choose s : ℝ) * Real.Gamma (r : ℝ) ≤ ((p : ℝ) + r) ^ r := by
  have hΓ : Real.Gamma (r : ℝ) = ((r - 1).factorial : ℝ) := by
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr']
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hΓ]
  have hbase := choose_factorial_degree_budget (p - 1) r s hs
  have hNat : (p - 2).choose s * (r - 1).factorial ≤ (p + r) ^ r := by
    have hp : p - 1 - 1 = p - 2 := by omega
    rw [hp] at hbase
    exact ((Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.sub_le r 1))).trans hbase).trans
      (Nat.pow_le_pow_left (by omega) r)
  exact_mod_cast hNat

lemma separating_label_scale_budget (p r s : ℕ) (hr : 2 ≤ r) (hs : s ≤ r)
    (T S : ℝ) (hT : 1 ≤ T) (hS : (p : ℝ) + r ≤ S) :
    ((p - 1).choose s : ℝ) * (2 * (r : ℝ) + 1) * Real.Gamma ((r - 1 : ℕ) : ℝ) * T ^ (r - 1) ≤
      (3 * T * S) ^ r := by
  have hT0 : 0 ≤ T := by linarith
  have hp0 : 0 ≤ (p : ℝ) + r := by positivity
  have hS0 : 0 ≤ S := hp0.trans hS
  have hΓ := separating_label_node_gamma_budget p r s hr hs
  have hpow : (3 * ((p : ℝ) + r)) ^ r ≤ (3 * S) ^ r :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hS (by norm_num)) _
  have ht : T ^ (r - 1) ≤ T ^ r := pow_le_pow_right₀ hT (Nat.sub_le _ _)
  have hnon : 0 ≤ ((p - 1).choose s : ℝ) * (2 * (r : ℝ) + 1) * Real.Gamma ((r - 1 : ℕ) : ℝ) := by
    have hΓ0 : 0 < Real.Gamma ((r - 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos
      (by exact_mod_cast (show 0 < r - 1 by omega))
    positivity
  calc
    _ ≤ (3 * S) ^ r * T ^ r := mul_le_mul (hΓ.trans hpow) ht (pow_nonneg hT0 _) (pow_nonneg (by positivity) _)
    _ = _ := by rw [← mul_pow]; congr 1; ring

lemma bounded_component_dimension_le (u s r : ℕ) (hr : 2 * u + s = r) :
    dimension u (s + 1) ≤ 2 * r := by
  unfold dimension
  omega

/-- Actual old bounded amplitudes vanish outside the loss-controlled node range. -/
lemma bounded_component_node_zero (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (u s r n : ℕ) (d : List ℕ) (hr : 2 * u + s = r) (hd : d.length = s)
    (hn : 2 * r < n) : ComplexCanonical.smallW P R z u (n :: d) = 0 := by
  have hdim : dimension u (n :: d).length < (n :: d).sum := by
    simp only [List.length_cons, List.sum_cons, hd]
    have hb := bounded_component_dimension_le u s r hr
    omega
  unfold ComplexCanonical.smallW WP.Analysis.complexSmallW
  rw [WP.Analysis.complexNormalized_excess P R u (n :: d) hdim z, mul_zero]

lemma bounded_component_node_norm_sum (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (u s r N : ℕ) (d : List ℕ) (hr : 2 * u + s = r) (hd : d.length = s)
    (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ n : ℕ, n ≤ 2 * r → ‖ComplexCanonical.smallW P R z u (n :: d) * f n‖ ≤ C) :
    ‖∑ n ∈ Finset.range N, ComplexCanonical.smallW P R z u (n :: d) * f n‖ ≤
      (2 * (r : ℝ) + 1) * C := by
  classical
  let S := (Finset.range N).filter (fun n => n ≤ 2 * r)
  have he : (∑ n ∈ Finset.range N, ComplexCanonical.smallW P R z u (n :: d) * f n) =
      ∑ n ∈ S, ComplexCanonical.smallW P R z u (n :: d) * f n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hn' : 2 * r < n := by
      simpa only [S, Finset.mem_filter, hn, true_and, not_le] using hnot
    rw [bounded_component_node_zero P R z u s r n d hr hd hn', zero_mul]
  have hsub : S ⊆ Finset.range (2 * r + 1) := by
    intro n hn
    have hb := (Finset.mem_filter.mp hn).2
    exact Finset.mem_range.mpr (by omega)
  have hcard : (S.card : ℝ) ≤ 2 * (r : ℝ) + 1 := by
    have hb := Finset.card_le_card hsub
    rw [Finset.card_range] at hb
    exact_mod_cast hb
  rw [he]
  calc
    _ ≤ ∑ n ∈ S, ‖ComplexCanonical.smallW P R z u (n :: d) * f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, C := Finset.sum_le_sum (fun n hn => hpoint n (Finset.mem_filter.mp hn).2)
    _ = (S.card : ℝ) * C := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hC

#print axioms separating_label_node_factorial_budget
#print axioms separating_label_node_gamma_budget
#print axioms kdv_label_gamma_budget
#print axioms separating_label_scale_budget
#print axioms bounded_component_node_zero
#print axioms bounded_component_node_norm_sum

end WP.HigherOrder.V5
