import Papers.WP.Proof.Analysis.GevreyOneMatching
import Math.Analysis.FiniteWatson

/-! Numerical Gevrey-one estimates used by the v5 extraction/absolute expansion.
These lemmas do not assert any remainder estimate for the paper's actual objects. -/
noncomputable section
namespace WP.Analysis.V5

/-- At a sufficiently small linear order, the first omitted Gevrey-one term is
exponentially small in the original scale. Constants precede the scale. -/
lemma gevreyOne_optimal_scalar (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ κ a H : ℝ, 0 < κ ∧ κ ≤ c ∧ 0 < a ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      let N := ⌊κ * h⌋₊ + 1
      B ^ N * (N.factorial : ℝ) / h ^ N ≤ Real.exp (-a * h) := by
  let κ : ℝ := min c (1 / (4 * B))
  have hκ : 0 < κ := lt_min hc (by positivity)
  have hcap : 4 * B * κ ≤ 1 := by
    have he := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp
      (min_le_right c (1 / (4 * B)))
    dsimp [κ]
    nlinarith
  let a : ℝ := κ * Real.log 2
  have ha : 0 < a := mul_pos hκ (Real.log_pos (by norm_num))
  let H : ℝ := max 1 κ⁻¹
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨κ, a, H, hκ, min_le_left _ _, ha, hH, ?_⟩
  intro h hhH
  have hh : 0 < h := hH.trans_le hhH
  have ht1 : 1 ≤ κ * h := by
    have he := mul_le_mul_of_nonneg_left ((le_max_right 1 κ⁻¹).trans hhH) hκ.le
    rw [mul_inv_cancel₀ hκ.ne'] at he
    exact he
  let N : ℕ := ⌊κ * h⌋₊ + 1
  have hNup : (N : ℝ) ≤ κ * h + 1 := by
    have hn := Nat.floor_le (mul_nonneg hκ.le hh.le)
    dsimp [N]
    push_cast
    linarith
  have hNup2 : (N : ℝ) ≤ 2 * κ * h := by linarith
  have hNlo : κ * h ≤ (N : ℝ) := by
    have hn := Nat.lt_floor_add_one (κ * h)
    dsimp [N]
    simpa only [Nat.cast_add, Nat.cast_one] using hn.le
  have hratio : B * (N : ℝ) / h ≤ 1 / 2 := by
    apply (div_le_iff₀ hh).mpr
    have hn := mul_le_mul_of_nonneg_left hNup2 hB.le
    have hb := mul_le_mul_of_nonneg_right hcap hh.le
    nlinarith
  have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast Nat.factorial_le_pow N
  have hexp : (1 / (2 : ℝ)) ^ N = Real.exp (-(N : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      div_pow, one_pow]
    simp only [one_div]
  change B ^ N * (N.factorial : ℝ) / h ^ N ≤ _
  calc
    _ ≤ B ^ N * (N : ℝ) ^ N / h ^ N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (pow_nonneg hB.le _))
        (pow_nonneg hh.le _)
    _ = (B * (N : ℝ) / h) ^ N := by rw [div_pow, mul_pow]
    _ ≤ (1 / (2 : ℝ)) ^ N := pow_le_pow_left₀ (by positivity) hratio _
    _ = Real.exp (-(N : ℝ) * Real.log 2) := hexp
    _ ≤ Real.exp (-a * h) := by
      apply Real.exp_le_exp.mpr
      dsimp [a]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- A genuine linear-scale exponential tail is below every single-factorial
Gevrey-one remainder. This statement keeps the exact factorial and denominator. -/
lemma exp_neg_linear_gevrey_one_bound (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (L : ℕ) :
    Real.exp (-a * h) ≤ a⁻¹ ^ L * (L.factorial : ℝ) / h ^ L := by
  simpa only [neg_mul] using WP.Analysis.exp_neg_factorial_bound a h ha hh L

/-- Uniform numerical postprocessing of an already proved Gevrey-one error;
the index type can contain all genera, cusp counts and other actual parameters. -/
lemma gevreyOne_optimal_remainder {ι : Type*} (F : ι → ℝ) (coeff : ι → ℕ → ℝ)
    (scale : ι → ℝ) (C B c H : ℝ) (hC : 0 < C) (hB : 0 < B) (hc : 0 < c)
    (hH : 0 < H)
    (herr : ∀ i : ι, ∀ K : ℕ, H ≤ scale i → (K : ℝ) ≤ c * scale i →
      |F i - ∑ j ∈ Finset.range (K + 1), coeff i j / scale i ^ j| ≤
        C * B ^ (K + 1) * ((K + 1).factorial : ℝ) / scale i ^ (K + 1)) :
    ∃ κ a H' : ℝ, 0 < κ ∧ κ ≤ c ∧ 0 < a ∧ 0 < H' ∧ ∀ i : ι, H' ≤ scale i →
      |F i - ∑ j ∈ Finset.range (⌊κ * scale i⌋₊ + 1), coeff i j / scale i ^ j| ≤
        C * Real.exp (-a * scale i) := by
  obtain ⟨κ, a, H₀, hκ, hκc, ha, hH₀, hopt⟩ := gevreyOne_optimal_scalar B c hB hc
  refine ⟨κ, a, max H H₀, hκ, hκc, ha, hH.trans_le (le_max_left _ _), ?_⟩
  intro i hi
  have hiH : H ≤ scale i := (le_max_left _ _).trans hi
  have hiH₀ : H₀ ≤ scale i := (le_max_right _ _).trans hi
  have hh : 0 < scale i := hH.trans_le hiH
  let K : ℕ := ⌊κ * scale i⌋₊
  have hK : (K : ℝ) ≤ c * scale i :=
    (Nat.floor_le (mul_nonneg hκ.le hh.le)).trans
      (mul_le_mul_of_nonneg_right hκc hh.le)
  have he := herr i K hiH hK
  have ho := hopt (scale i) hiH₀
  change B ^ (K + 1) * ((K + 1).factorial : ℝ) / scale i ^ (K + 1) ≤ _ at ho
  exact he.trans (by convert mul_le_mul_of_nonneg_left ho hC.le using 1; ring)

end WP.Analysis.V5
