import Papers.WP.Proof.HigherOrder.RatioRemainderPairing

/-! Single-weight form of the exact finite-product remainder.  The square-root
rescaling below is purely algebraic: this theorem imposes no size-window or
smallness hypothesis, and keeps exactly one unknown factor error per term. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma finite_product_remainder_single_weight_bound
    (x : ℕ → ℝ) (f : ℕ → Series) (P E : ℕ → ℕ → ℝ)
    (n q : ℕ) (hq : 1 ≤ q) (Z h V : ℝ)
    (hZ : 0 ≤ Z) (hh : 0 < h) (hV : 0 ≤ V)
    (hP : ∀ s i, 0 ≤ P s i) (hE : ∀ s i, 0 ≤ E s i)
    (hX : ∀ k < n, |x k| ≤ V)
    (hcoeff : ∀ s < n, ∀ i < q,
      |PowerSeries.coeff i (∏ k ∈ Finset.range s, f k)| ≤ P s i * Z ^ i)
    (herr : ∀ s < n, ∀ m : ℕ, 1 ≤ m → m ≤ q →
      |x s - truncationValue (f s) m (1 / h)| ≤ E s m * Z ^ m / h ^ m) :
    |(∏ k ∈ Finset.range n, x k) -
      truncationValue (∏ k ∈ Finset.range n, f k) q (1 / h)| ≤
      (Z ^ q / h ^ q) * (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range q,
        P s i * E s (q - i) * V ^ (n - (s + 1))) := by
  have hsqrt (i : ℕ) : (Real.sqrt Z) ^ (2 * i) = Z ^ i := by
    rw [pow_mul, Real.sq_sqrt hZ]
  simpa only [hsqrt] using finite_product_remainder_scaled_bound x f P E n q hq
    (Real.sqrt Z) h V (Real.sqrt_nonneg Z) hh hV hP hE hX
    (by simpa only [hsqrt] using hcoeff)
    (by simpa only [hsqrt] using herr)

end WP.HigherOrder.V5
