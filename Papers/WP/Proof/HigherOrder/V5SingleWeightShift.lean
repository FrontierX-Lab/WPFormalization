import Papers.WP.Proof.HigherOrder.V5GevreyPathWeights
import Papers.WP.Proof.HigherOrder.ComplexShiftBounds
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false

/-! V5 C1: the genuine complexity substitution with a single order weight.
The bounds use finite coefficient data, not a completed hierarchy assumption. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma exponentialOrderScale_nonneg {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (p j : ℕ) : 0 ≤ exponentialOrderScale M a p j := by
  unfold exponentialOrderScale
  positivity

lemma order_le_exponentialOrderScale {M a : ℝ} {p j : ℕ}
    (ha : 0 < a) (haM : a ≤ M) : (j : ℝ) ≤ exponentialOrderScale M a p j := by
  have hmul := mul_le_mul_of_nonneg_right haM (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  unfold exponentialOrderScale
  have hj : (j : ℝ) ≤ M * j / a := (le_div_iff₀ ha).mpr (by nlinarith only [hmul])
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

lemma exponentialOrderScale_mono {M a : ℝ} {p q i j : ℕ}
    (hM : 0 ≤ M) (ha : 0 < a) (hp : p ≤ q) (hi : i ≤ j) :
    exponentialOrderScale M a p i ≤ exponentialOrderScale M a q j := by
  unfold exponentialOrderScale
  exact add_le_add (by exact_mod_cast hp)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hM) ha.le)

lemma shifted_marking_order_scale_le {M a : ℝ} {p p' r v j : ℕ}
    (ha : 0 < a) (haM : a ≤ M) (hpp : p' ≤ p + r) (hrv : r + v ≤ j) :
    exponentialOrderScale M a p' v ≤ exponentialOrderScale M a p j := by
  have hpR : (p' : ℝ) ≤ (p : ℝ) + r := by exact_mod_cast hpp
  have hvR : (r : ℝ) + v ≤ j := by exact_mod_cast hrv
  have hM : 0 ≤ M := ha.le.trans haM
  have hr := mul_le_mul_of_nonneg_right haM (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have hv := mul_le_mul_of_nonneg_left hvR hM
  unfold exponentialOrderScale
  have hmul : ((p' : ℝ) + M * v / a) * a ≤ ((p : ℝ) + M * j / a) * a := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne']
    nlinarith
  exact (mul_le_mul_iff_left₀ ha).mp (by nlinarith only [hmul])

lemma shifted_child_scale_le_parent_add_one {M a : ℝ} {p p' j k : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (hkj : k < j) (hpp : p' ≤ p + 1) :
    exponentialOrderScale M (a * k / j) p' k ≤ exponentialOrderScale M a p j + 1 := by
  rw [child_exponent_scale_identity ha hk hkj]
  have hpR : (p' : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hpp
  unfold exponentialOrderScale
  linarith

lemma parent_add_one_pow_bound {M a : ℝ} {p j k : ℕ}
    (hM : 0 < M) (ha : 0 < a) (hj : 1 ≤ j) (hk : k ≤ j) :
    (exponentialOrderScale M a p j + 1) ^ k ≤
      exponentialOrderScale M a p j ^ k * Real.exp (a / M) := by
  let Z := exponentialOrderScale M a p j
  have hZ : 0 < Z := exponentialOrderScale_pos hM ha hj
  have hkR : (k : ℝ) ≤ j := by exact_mod_cast hk
  have hjZ : (j : ℝ) / Z ≤ a / M := by
    apply (div_le_div_iff₀ hZ hM).mpr
    have he : a * Z = a * p + M * j := by dsimp [Z, exponentialOrderScale]; field_simp
    rw [he]
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 1 / Z)
    (by simpa only [add_comm] using Real.add_one_le_exp (1 / Z)) k
  have hexp : Real.exp (1 / Z) ^ k = Real.exp ((k : ℝ) / Z) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbase : (Z + 1) ^ k = Z ^ k * (1 + 1 / Z) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  change (Z + 1) ^ k ≤ Z ^ k * Real.exp (a / M)
  rw [hbase]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hZ.le _)
  rw [hexp] at hpow
  exact hpow.trans (Real.exp_le_exp.mpr
    ((div_le_div_of_nonneg_right hkR hZ.le).trans hjZ))

lemma parent_add_two_pow_bound {M a : ℝ} {p j k : ℕ}
    (hM : 0 < M) (ha : 0 < a) (hj : 1 ≤ j) (hk : k ≤ j) :
    (exponentialOrderScale M a p j + 2) ^ k ≤
      exponentialOrderScale M a p j ^ k * Real.exp (2 * a / M) := by
  have hplus : exponentialOrderScale M a (p + 1) j = exponentialOrderScale M a p j + 1 := by
    unfold exponentialOrderScale
    push_cast
    ring
  have h1 := parent_add_one_pow_bound (p := p + 1) hM ha hj hk
  rw [hplus] at h1
  have h2 := parent_add_one_pow_bound (p := p) hM ha hj hk
  calc
    _ = (exponentialOrderScale M a p j + 1 + 1) ^ k := by congr 1; ring
    _ ≤ (exponentialOrderScale M a p j + 1) ^ k * Real.exp (a / M) := h1
    _ ≤ (exponentialOrderScale M a p j ^ k * Real.exp (a / M)) * Real.exp (a / M) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A single common child exponent works simultaneously for every lower order,
including order zero, without introducing the inadmissible value a'=0. -/
lemma common_child_weight_le_parent_add_one {M a : ℝ} {p p' N i : ℕ}
    (hM : 0 ≤ M) (ha : 0 < a) (hN : 1 ≤ N) (hi : i < N) (hpp : p' ≤ p + 1) :
    exponentialOrderScale M (a * N / (N + 1 : ℕ)) p' i ≤ exponentialOrderScale M a p N + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNp : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hiR : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
  have hmul := mul_le_mul_of_nonneg_right hiR (show 0 ≤ (N : ℝ) + 1 by positivity)
  have hbudget : (i : ℝ) * (N + 1) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hb : M * i / (a * N / (N + 1 : ℕ)) ≤ M * N / a := by
    apply (div_le_div_iff₀ (div_pos (mul_pos ha hN0) hNp) ha).mpr
    have halloc := mul_le_mul_of_nonneg_left hbudget hM
    push_cast
    field_simp
    nlinarith only [halloc]
  have hpR : (p' : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hpp
  unfold exponentialOrderScale
  linarith

lemma normalized_common_child_path_gap {M a : ℝ} {p N D : ℕ}
    (ha : 0 < a) (hM : 2 ≤ M) (hp : 1 ≤ p) (hN : 1 ≤ N) :
    ((D : ℝ) + p + 1) * Real.exp (-(a - a * N / (N + 1 : ℕ)) * D) ≤
      6 * exponentialOrderScale M a p N := by
  have hg := normalized_linear_path_gap (j := N + 1) (k := N) (D := D) ha hM hp (by omega)
  have hphase : a - a * N / (N + 1 : ℕ) = a * (((N + 1 : ℕ) : ℝ) - N) / (N + 1 : ℕ) := by
    have hden : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
  have hscale : exponentialOrderScale M a p (N + 1) ≤ 2 * exponentialOrderScale M a p N := by
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hMn := mul_le_mul_of_nonneg_left hNR (show 0 ≤ M / a by positivity)
    have hleMN : M / a ≤ M * N / a := by convert hMn using 1 <;> ring
    have he : exponentialOrderScale M a p (N + 1) = exponentialOrderScale M a p N + M / a := by
      unfold exponentialOrderScale
      push_cast
      ring
    have hle : M / a ≤ exponentialOrderScale M a p N := by
      unfold exponentialOrderScale
      linarith [Nat.cast_nonneg (α := ℝ) p]
    rw [he]
    linarith
  rw [hphase]
  exact hg.trans (by linarith)

/-- A shift bounded by one uses one power per extracted degree, not two. -/
lemma complex_inverse_linear_pow_coeff_single_weight (c : ℂ) (S : ℝ) (a q j : ℕ)
    (haj : a + q ≤ j) (hc : ‖c‖ ≤ 1) (hS : (j : ℝ) ≤ S) :
    ‖PowerSeries.coeff q (((1 - C c * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a)‖ ≤
      S ^ q / (q.factorial : ℝ) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  by_cases ha : a = 0
  · subst a
    cases q with
    | zero => simp
    | succ q => simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, norm_zero]; positivity
  rw [complex_inverse_linear_pow_coeff c a q (by omega), norm_mul, norm_pow,
    Complex.norm_natCast]
  have hchoose : (Nat.choose (a + q - 1) q : ℝ) ≤ S ^ q / (q.factorial : ℝ) := by
    apply (Nat.choose_le_pow_div q (a + q - 1)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact (show ((a + q - 1 : ℕ) : ℝ) ≤ j by exact_mod_cast (show a + q - 1 ≤ j by omega)).trans hS
  calc
    _ ≤ (Nat.choose (a + q - 1) q : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (norm_nonneg c) hc q)
        (Nat.cast_nonneg _)
    _ ≤ _ := by simpa using hchoose

/-- The actual complex substitution t/(1-ct) preserves the single order weight. -/
lemma complex_shift_single_weight_majorant (c : ℂ) (S : ℝ) (f : PowerSeries ℂ)
    (e : ℕ → ℝ) (K j : ℕ) (hK : K ≤ j) (hc : ‖c‖ ≤ 1) (hS : (j : ℝ) ≤ S)
    (he : ∀ i : ℕ, 0 ≤ e i)
    (hf : ∀ i : ℕ, i ≤ K → ‖PowerSeries.coeff i f‖ ≤ e i * S ^ i) :
    ‖PowerSeries.coeff K (f.subst (PowerSeries.X * (1 - C c * PowerSeries.X)⁻¹))‖ ≤
      S ^ K * PowerSeries.coeff K ((PowerSeries.exp ℝ) * PowerSeries.mk e) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  rw [exp_series_convolution_coeff, complex_shift_coeff_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (K + 1), e i * S ^ K / ((K - i).factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
      rw [norm_mul]
      have hd := complex_inverse_linear_pow_coeff_single_weight c S i (K - i) j (by omega) hc hS
      apply (mul_le_mul (hf i hiK) hd (norm_nonneg _)
        (mul_nonneg (he i) (pow_nonneg hS0 _))).trans_eq
      have hp : S ^ i * S ^ (K - i) = S ^ K := by rw [← pow_add, Nat.add_sub_of_le hiK]
      calc
        _ = e i * (S ^ i * S ^ (K - i)) / ((K - i).factorial : ℝ) := by ring
        _ = _ := by rw [hp]
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

/-- All bounded shifts in a separating term share one exponential loss in r. -/
lemma inverse_linear_product_single_weight {ι : Type*} (s : Finset ι)
    (a : ι → ℕ) (c : ι → ℝ) (r S : ℝ) (q j : ℕ)
    (hr : 0 ≤ r) (hS : (j : ℝ) ≤ S)
    (ha : 1 ≤ ∑ i ∈ s, a i) (haj : (∑ i ∈ s, a i) + q ≤ j)
    (hc : ∀ i ∈ s, |c i| ≤ r) :
    |PowerSeries.coeff q (∏ i ∈ s, ((1 - C (c i) * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a i)| ≤
      S ^ q * Real.exp r := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  have hb := inverse_linear_product_coeff_bound s a c r hc q
  rw [inverse_linear_pow_coeff _ _ _ ha] at hb
  have hchoose : (Nat.choose ((∑ i ∈ s, a i) + q - 1) q : ℝ) ≤ S ^ q / (q.factorial : ℝ) := by
    apply (Nat.choose_le_pow_div q _).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact (show (((∑ i ∈ s, a i) + q - 1 : ℕ) : ℝ) ≤ j by
      exact_mod_cast (show (∑ i ∈ s, a i) + q - 1 ≤ j by omega)).trans hS
  calc
    _ ≤ (Nat.choose ((∑ i ∈ s, a i) + q - 1) q : ℝ) * r ^ q := hb
    _ ≤ S ^ q / (q.factorial : ℝ) * r ^ q :=
      mul_le_mul_of_nonneg_right hchoose (pow_nonneg hr _)
    _ = S ^ q * (r ^ q / (q.factorial : ℝ)) := by ring
    _ ≤ S ^ q * Real.exp r := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp r hr q)
      (pow_nonneg hS0 _)

#print axioms shifted_marking_order_scale_le
#print axioms parent_add_one_pow_bound
#print axioms common_child_weight_le_parent_add_one
#print axioms normalized_common_child_path_gap
#print axioms complex_shift_single_weight_majorant
#print axioms inverse_linear_product_single_weight

end WP.HigherOrder.V5
