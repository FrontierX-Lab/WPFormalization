import Papers.WP.Proof.HigherOrder.ScalarScaledRemainders
import Papers.WP.Proof.HigherOrder.ProductCoefficientBounds

/-! Pure finite product/inverse identities with one power per order.
The square-root change of numerical scale is used only in these algebraic
lemmas, which have no small-weight or L²/h hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma product_remainder_single_weight_uniform (x y : ℝ) (f g : Series) (q : ℕ) (hq : 1 ≤ q)
    (S h X Cq : ℝ) (e E : ℕ → ℝ) (hS : 0 ≤ S) (hh : 0 < h) (hX : 0 ≤ X) (hCq : 0 ≤ Cq)
    (he : ∀ i, 0 ≤ e i) (hE : ∀ i, 0 ≤ E i) (hy : |y| ≤ X)
    (hx : |x - truncationValue f q (1 / h)| ≤ Cq * S ^ q / h ^ q)
    (hf : ∀ i : ℕ, i < q → |PowerSeries.coeff i f| ≤ e i * S ^ i)
    (hg : ∀ k : ℕ, 1 ≤ k → k ≤ q → |y - truncationValue g k (1 / h)| ≤ E k * S ^ k / h ^ k) :
    |x * y - truncationValue (f * g) q (1 / h)| ≤
      (S ^ q / h ^ q) * (Cq * X + ∑ i ∈ Finset.range q, e i * E (q - i)) := by
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by rw [pow_mul, Real.sq_sqrt hS]
  simpa only [hsqrt] using product_remainder_scaled_bound_uniform x y f g q hq (Real.sqrt S) h X Cq e E
    (Real.sqrt_nonneg S) hh hX hCq he hE hy (by simpa only [hsqrt] using hx)
    (by simpa only [hsqrt] using hf) (by simpa only [hsqrt] using hg)

lemma inverse_remainder_single_weight_bound (x : ℝ) (f d : Series) (hfd : f * d = 1) (hc : 1 / 2 ≤ x)
    (q : ℕ) (hq : 1 ≤ q) (S h : ℝ) (e E : ℕ → ℝ) (hS : 0 ≤ S) (hh : 0 < h)
    (he : ∀ i, 0 ≤ e i) (hE : ∀ i, 0 ≤ E i)
    (hd : ∀ i : ℕ, i < q → |PowerSeries.coeff i d| ≤ e i * S ^ i)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ q → |x - truncationValue f k (1 / h)| ≤ E k * S ^ k / h ^ k) :
    |x⁻¹ - truncationValue d q (1 / h)| ≤ (S ^ q / h ^ q) * (2 * ∑ i ∈ Finset.range q, e i * E (q - i)) := by
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by rw [pow_mul, Real.sq_sqrt hS]
  simpa only [hsqrt] using inverse_remainder_scaled_bound x f d hfd hc q hq (Real.sqrt S) h e E
    (Real.sqrt_nonneg S) hh he hE (by simpa only [hsqrt] using hd) (by simpa only [hsqrt] using hf)

lemma product_coeff_single_weight_degree_bound (f g : Series) (n : ℕ) (C B S E : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hS : 0 ≤ S) (hE : 0 < E)
    (hf : ∀ i : ℕ, i ≤ n → |PowerSeries.coeff i f| ≤ C * B ^ i * S ^ i)
    (hg : ∀ i : ℕ, i ≤ n → |PowerSeries.coeff i g| ≤ C * B ^ i * S ^ i * E) :
    |PowerSeries.coeff n (f * g)| ≤ (2 * C ^ 2) * (2 * max B 1) ^ n * S ^ n * E := by
  let gg := PowerSeries.C E⁻¹ * g
  have hgg (i : ℕ) (hi : i ≤ n) : |PowerSeries.coeff i gg| ≤ C * B ^ i * S ^ i := by
    dsimp [gg]
    rw [PowerSeries.coeff_C_mul, abs_mul, abs_inv, abs_of_pos hE]
    have hh := mul_le_mul_of_nonneg_left (hg i hi) (inv_nonneg.mpr hE.le)
    exact hh.trans_eq (by field_simp)
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by rw [pow_mul, Real.sq_sqrt hS]
  have hb := product_coeff_scaled_exponential f gg n C B (Real.sqrt S) hC hB (Real.sqrt_nonneg S)
    (by simpa only [hsqrt] using hf) (by simpa only [hsqrt] using hgg)
  simp only [hsqrt] at hb
  have heq : f * g = PowerSeries.C E * (f * gg) := by
    have hc : (PowerSeries.C E * PowerSeries.C E⁻¹ : Series) = 1 := by rw [← map_mul]; simp [hE.ne']
    dsimp [gg]
    calc
      _ = 1 * (f * g) := by ring
      _ = (PowerSeries.C E * PowerSeries.C E⁻¹) * (f * g) := by rw [hc]
      _ = _ := by ring
  rw [heq, PowerSeries.coeff_C_mul, abs_mul, abs_of_pos hE]
  exact (mul_le_mul_of_nonneg_left hb hE.le).trans_eq (by ring)

#print axioms product_remainder_single_weight_uniform
#print axioms inverse_remainder_single_weight_bound
#print axioms product_coeff_single_weight_degree_bound
end WP.HigherOrder.V5
