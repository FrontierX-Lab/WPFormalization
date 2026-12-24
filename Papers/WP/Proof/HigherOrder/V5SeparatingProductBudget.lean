import Papers.WP.Proof.HigherOrder.V5SeparatingRatioPrefix
import Papers.WP.Proof.HigherOrder.V5FiniteProductRemainder

/-! Linear single-remainder finite products keep one order weight. Joint
known-prefix costs and bounded actual scalar suffixes cost exponentially in
the topology loss, never quadratically in that loss. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma convolution_geometric_forcing_bound (B : ℝ) (hB : 0 ≤ B) (q : ℕ) (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i) :
    (∑ i ∈ Finset.range q, B ^ i * (E (q - i) + B ^ (q - i))) ≤
      (∑ i ∈ Finset.range q, (2 * B) ^ i * E (q - i)) + (2 * B) ^ q := by
  simp only [mul_add, Finset.sum_add_distrib]
  apply add_le_add
  · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB (by linarith : B ≤ 2 * B) i) (hE _))
  · have he : (∑ i ∈ Finset.range q, B ^ i * B ^ (q - i)) = (q : ℝ) * B ^ q := by
      calc
        _ = ∑ _i ∈ Finset.range q, B ^ q := Finset.sum_congr rfl (fun i hi => by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi).le])
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast q.lt_two_pow_self.le) (pow_nonneg hB q)

lemma finite_product_single_weight_geometric_uniform
    (x : ℕ → ℝ) (f : ℕ → Series) (n q r : ℕ) (hq : 1 ≤ q) (hnr : n ≤ 2 * r)
    (Z h V Dp De B ED : ℝ) (hZ : 0 ≤ Z) (hh : 0 < h) (hV : 1 ≤ V)
    (hDp : 0 ≤ Dp) (hDe : 0 ≤ De) (hB : 0 ≤ B) (hED : 0 ≤ ED)
    (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hX : ∀ a : ℕ, a < n → |x a| ≤ V)
    (hcoeff : ∀ a : ℕ, a < n → ∀ i : ℕ, i < q →
      |PowerSeries.coeff i (∏ k ∈ Finset.range a, f k)| ≤ Dp ^ r * B ^ i * Z ^ i)
    (herr : ∀ a : ℕ, a < n → ∀ m : ℕ, 1 ≤ m → m ≤ q →
      |x a - truncationValue (f a) m (1 / h)| ≤ De ^ r * (E m + B ^ m) * ED * Z ^ m / h ^ m) :
    |(∏ a ∈ Finset.range n, x a) - truncationValue (∏ a ∈ Finset.range n, f a) q (1 / h)| ≤
      (3 * Dp * De * V ^ 2) ^ r * Z ^ q / h ^ q * ED *
        ((∑ i ∈ Finset.range q, (2 * B) ^ i * E (q - i)) + (2 * B) ^ q) := by
  have hV0 : 0 ≤ V := by linarith
  have hb := finite_product_remainder_single_weight_bound x f
    (fun _ i => Dp ^ r * B ^ i) (fun _ m => De ^ r * (E m + B ^ m) * ED) n q hq Z h V
    hZ hh hV0 (by intro a i; positivity) (by intro a i; have hei := hE i; positivity) hX hcoeff herr
  let Q := ∑ i ∈ Finset.range q, B ^ i * (E (q - i) + B ^ (q - i))
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i hi => by have hei := hE (q - i); positivity)
  have hterm (a : ℕ) (_ha : a < n) (i : ℕ) (_hi : i < q) :
      (Dp ^ r * B ^ i) * (De ^ r * (E (q - i) + B ^ (q - i)) * ED) * V ^ (n - (a + 1)) ≤
        (Dp ^ r * De ^ r * V ^ (2 * r) * ED) * (B ^ i * (E (q - i) + B ^ (q - i))) := by
    have hei := hE (q - i)
    have hv := pow_le_pow_right₀ hV (show n - (a + 1) ≤ 2 * r by omega)
    have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ (Dp ^ r * B ^ i) * (De ^ r * (E (q - i) + B ^ (q - i)) * ED) by positivity)
    exact ht.trans_eq (by ring)
  have hsum : (∑ a ∈ Finset.range n, ∑ i ∈ Finset.range q,
      (Dp ^ r * B ^ i) * (De ^ r * (E (q - i) + B ^ (q - i)) * ED) * V ^ (n - (a + 1))) ≤
      (3 * Dp * De * V ^ 2) ^ r * ED * Q := by
    calc
      _ ≤ ∑ _a ∈ Finset.range n, ∑ i ∈ Finset.range q,
          (Dp ^ r * De ^ r * V ^ (2 * r) * ED) * (B ^ i * (E (q - i) + B ^ (q - i))) :=
        Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun i hi => hterm a (Finset.mem_range.mp ha) i (Finset.mem_range.mp hi)))
      _ = (n : ℝ) * (Dp ^ r * De ^ r * V ^ (2 * r) * ED * Q) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rfl
      _ ≤ (3 : ℝ) ^ r * (Dp ^ r * De ^ r * V ^ (2 * r) * ED * Q) := by
        have hn : (n : ℝ) ≤ (3 : ℝ) ^ r := by
          exact_mod_cast hnr.trans ((Nat.le_add_right (2 * r) 1).trans (node_count_le_three_pow r))
        exact mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by dsimp [Q]; rw [pow_mul]; simp only [mul_pow]; ring
  have hconv := convolution_geometric_forcing_bound B hB q E hE
  apply hb.trans
  calc
    _ ≤ (Z ^ q / h ^ q) * ((3 * Dp * De * V ^ 2) ^ r * ED * Q) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (Z ^ q / h ^ q) * ((3 * Dp * De * V ^ 2) ^ r * ED *
        ((∑ i ∈ Finset.range q, (2 * B) ^ i * E (q - i)) + (2 * B) ^ q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconv (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms convolution_geometric_forcing_bound
#print axioms finite_product_single_weight_geometric_uniform
end WP.HigherOrder.V5
