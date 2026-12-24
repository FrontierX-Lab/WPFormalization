import Papers.WP.Proof.HigherOrder.V5ActualMergerCoordinateRow
import Papers.WP.Proof.HigherOrder.ZeroConstantProductRemainder
import Papers.WP.Proof.HigherOrder.RecursiveHandle
import Papers.WP.Proof.Marked.UniformCorrectionBounds

/-! Handle single-weight algebra, positive-exponent lower-order genus errors,
and the small-weight genus reduction. None of these lemmas assumes an
actual handle atom, row, or all-order producer. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma small_exponential_weight_genus_three (g p L : ℕ) (M A a : ℝ)
    (hAM : 2 * A ≤ M) (ha : 0 < a) (haA : a ≤ A) (hL : 2 ≤ L)
    (hh : 1 ≤ complexity g p)
    (hsmall : exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 / 2) :
    3 ≤ g := by
  have hhR : (0 : ℝ) < complexity g p := by exact_mod_cast (show 0 < complexity g p by omega)
  have h2a : 2 * a ≤ M := by linarith
  have hML : 2 * (L : ℝ) ≤ M * L / a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith [mul_le_mul_of_nonneg_right h2a (Nat.cast_nonneg L)]
  have hZ : (p : ℝ) + 4 ≤ exponentialOrderScale M a p L := by
    unfold exponentialOrderScale
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hz1 : exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 :=
    hsmall.trans_le (by norm_num)
  have hZh : exponentialOrderScale M a p L < complexity g p := by
    simpa only [one_mul] using (div_lt_iff₀ hhR).mp hz1
  by_contra hnot
  have hc : complexity g p ≤ p + 2 := by unfold complexity; omega
  have hcR : (complexity g p : ℝ) ≤ p + 2 := by exact_mod_cast hc
  linarith

lemma complexityShift_one_X_coeff_single_weight (f : Series) (n : ℕ) (C B S : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hS : 1 ≤ S)
    (hf : ∀ j : ℕ, j ≤ n → |PowerSeries.coeff j f| ≤ C * B ^ j * S ^ j) :
    |PowerSeries.coeff (n + 1) (complexityShift 1 (PowerSeries.X * f))| ≤
      C * (2 * max B 1) ^ n * S ^ n := by
  have hS0 : 0 ≤ S := by linarith
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by rw [pow_mul, Real.sq_sqrt hS0]
  have hroot : 1 ≤ Real.sqrt S := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS
  simpa only [hsqrt] using complexityShift_one_X_coeff_scaled f n C B (Real.sqrt S) hC hB hroot
    (by simpa only [hsqrt] using hf)

lemma zero_constant_product_single_weight_step (x y : ℝ) (f g : Series) (L : ℕ) (hL : 2 ≤ L)
    (S h R C B Y₀ : ℝ) (H : ℕ → ℝ) (hS : 0 ≤ S) (hh : 0 < h)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hY₀ : 0 ≤ Y₀) (hH : ∀ j, 0 ≤ H j)
    (hf₀ : PowerSeries.coeff 0 f = 0) (hy : |y| ≤ Y₀)
    (hx : |x - truncationValue f L (1 / h)| ≤ R * S ^ (L - 1) / h ^ L)
    (hf : ∀ i : ℕ, i < L - 1 → |PowerSeries.coeff (i + 1) f| ≤ C * B ^ i * S ^ i)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ L - 1 →
      |y - truncationValue g j (1 / h)| ≤ H j * S ^ j / h ^ j) :
    |x * y - truncationValue (f * g) L (1 / h)| ≤
      S ^ (L - 1) / h ^ L * (Y₀ * R + C * ∑ i ∈ Finset.range (L - 1), B ^ i * H (L - 1 - i)) := by
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by rw [pow_mul, Real.sq_sqrt hS]
  simpa only [hsqrt] using zero_constant_product_scaled_step x y f g L hL (Real.sqrt S) h R C B Y₀ H
    (Real.sqrt_nonneg S) hh hR hC hB hY₀ hH hf₀ hy
    (by simpa only [hsqrt] using hx) (by simpa only [hsqrt] using hf) (by simpa only [hsqrt] using hg)

lemma genus_lower_order_exponential_parent_bound
    (P : PsiTheory) (M A σ₁ a : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (haA : a ≤ A)
    (g p L : ℕ) (hg : 2 ≤ g) (hp : 1 ≤ p) (hL : 2 ≤ L)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hprev : ∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
      ExponentialRemainderStage P M A σ₁ s q (E q)) :
    ∀ q : ℕ, 1 ≤ q → q ≤ L - 1 →
      |genusCorrection P g p Y - truncationValue (formalGenus P Y p) q (1 / (complexity g p : ℝ))| ≤
        E q * exponentialOrderScale M a p L ^ q / (complexity g p : ℝ) ^ q := by
  intro q hq hqL
  have hqLt : q < L := by omega
  have hb : |genusCorrection P g p Y - truncationValue (formalGenus P Y p) q (1 / (complexity g p : ℝ))| ≤
      E q * exponentialOrderScale M a p q ^ q / (complexity g p : ℝ) ^ q := by
    by_cases hp1 : p = 1
    · have hc := hprev q hq hqLt 3
      change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => p = 1) M A q (E q) at hc
      exact hc a ha haA g p hp1 hp (by unfold Stable; omega) (by unfold complexity; omega) Y hY
    · have hc := hprev q hq hqLt 2
      change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => 2 ≤ p) M A q (E q) at hc
      exact hc a ha haA g p (by omega) hp (by unfold Stable; omega) (by unfold complexity; omega) Y hY
  exact hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM ha _ _)
        (exponentialOrderScale_mono hM ha le_rfl (by omega)) q) (hE q)) (by positivity))

#print axioms small_exponential_weight_genus_three
#print axioms complexityShift_one_X_coeff_single_weight
#print axioms zero_constant_product_single_weight_step
#print axioms genus_lower_order_exponential_parent_bound
#print axioms WP.genusCorrection_abs_uniform
end WP.HigherOrder.V5
