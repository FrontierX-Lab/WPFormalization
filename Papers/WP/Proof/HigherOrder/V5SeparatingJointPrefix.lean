import Papers.WP.Proof.HigherOrder.V5JointLinearCoordinateRows
import Papers.WP.Proof.HigherOrder.RatioFactorBounds
import Papers.WP.Proof.HigherOrder.V5JointShiftMajorant

/-! Real finite shift families share one denominator budget. In particular,
the exponential shift cost is paid once for a known product prefix, rather
than once per factor. No actual error estimate is assumed in this algebra. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma real_shifted_product_single_weight_bound {ι : Type*} (s : Finset ι)
    (f : ι → Series) (F : ι → Series) (c : ι → ℝ) (a : ι → ℕ)
    (r S : ℝ) (n L : ℕ) (hr : 0 ≤ r) (hS : (L : ℝ) ≤ S)
    (ha : 1 ≤ ∑ i ∈ s, a i) (han : (∑ i ∈ s, a i) + n ≤ L)
    (hc : ∀ i ∈ s, |c i| ≤ r)
    (hF : ∀ i ∈ s, ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (F i))
    (hf : ∀ i ∈ s, ∀ k : ℕ, k ≤ n → |PowerSeries.coeff k (f i)| ≤ S ^ k * PowerSeries.coeff k (F i)) :
    |PowerSeries.coeff n (∏ i ∈ s, complexityShift (c i) (f i) *
      ((1 - C (c i) * PowerSeries.X : Series)⁻¹) ^ a i)| ≤
      Real.exp r * S ^ n * PowerSeries.coeff n (geometricMajorant * ∏ i ∈ s, F i) := by
  have hb := shifted_product_single_weight_bound s (fun i => ComplexCanonical.ofRealSeries (f i)) F
    (fun i => (c i : ℂ)) a r S n L hr hS ha han
    (by intro i hi; simpa only [Complex.norm_real, Real.norm_eq_abs] using hc i hi) hF
    (by intro i hi k hk; simpa only [ComplexCanonical.ofRealSeries_coeff, Complex.norm_real, Real.norm_eq_abs] using hf i hi k hk)
  have hmap : ComplexCanonical.ofRealSeries (∏ i ∈ s, complexityShift (c i) (f i) *
      ((1 - C (c i) * PowerSeries.X : Series)⁻¹) ^ a i) =
      ∏ i ∈ s, ComplexCanonical.complexityShift (c i : ℂ) (ComplexCanonical.ofRealSeries (f i)) *
        ((1 - C (c i : ℂ) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a i := by
    simp only [map_prod, map_mul, map_pow, ComplexCanonical.ofRealSeries_complexityShift,
      ComplexCanonical.ofRealSeries_inv, map_sub, map_one, ComplexCanonical.ofRealSeries_C,
      ComplexCanonical.ofRealSeries_X]
  rw [← hmap, ComplexCanonical.ofRealSeries_coeff, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

def coefficientGeometricSeries (C B : ℝ) : Series := PowerSeries.mk (fun i => C * B ^ i)

lemma geometric_majorant_power_coefficient_bound (C B : ℝ) (hC : 1 ≤ C) (hB : 1 ≤ B) (n k : ℕ) :
    PowerSeries.coeff k (geometricMajorant * coefficientGeometricSeries C B ^ n) ≤ (2 * C) ^ (n + 1) * (2 * B) ^ k := by
  let f : ℕ → Series := fun a => if a < n then coefficientGeometricSeries C B else geometricMajorant
  have hprod : (∏ a ∈ Finset.range (n + 1), f a) = geometricMajorant * coefficientGeometricSeries C B ^ n := by
    rw [Finset.prod_range_succ]
    have he : (∏ a ∈ Finset.range n, f a) = coefficientGeometricSeries C B ^ n := by
      calc
        _ = ∏ _a ∈ Finset.range n, coefficientGeometricSeries C B :=
          Finset.prod_congr rfl (fun a ha => by simp only [f, ite_eq_left (Finset.mem_range.mp ha)])
        _ = _ := by simp
    rw [he]
    simp only [f, lt_self_iff_false, ite_false]
    ring
  have hdata (a : ℕ) (_ha : a < n + 1) (i : ℕ) (_hi : i ≤ k) :
      |PowerSeries.coeff i (f a)| ≤ C * B ^ i * (1 : ℝ) ^ (2 * i) := by
    dsimp only [f]
    split_ifs
    · simp only [coefficientGeometricSeries, PowerSeries.coeff_mk, one_pow, mul_one,
        abs_of_nonneg (by positivity : 0 ≤ C * B ^ i)]
      exact le_rfl
    · simp only [geometricMajorant_coeff, abs_one, one_pow, mul_one]
      exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hB)
  have hb := finite_product_coeff_geometric f (n + 1) k C B 1 (by linarith) (by linarith) (by norm_num) hdata k le_rfl
  rw [hprod] at hb
  simpa only [one_pow, mul_one] using (le_abs_self _).trans hb

/-- Known prefixes with O(r) factors have only an exponential cost in r. -/
lemma real_shifted_product_geometric_prefix_bound {ι : Type*} (s : Finset ι)
    (f : ι → Series) (c : ι → ℝ) (a : ι → ℕ) (r n L : ℕ) (C B S : ℝ)
    (_hr : 1 ≤ r) (hC : 1 ≤ C) (hB : 1 ≤ B) (hS : (L : ℝ) ≤ S)
    (ha : 1 ≤ ∑ i ∈ s, a i) (har : (∑ i ∈ s, a i) ≤ r) (hrn : r + n ≤ L)
    (hcard : s.card + 1 ≤ 3 * r) (hc : ∀ i ∈ s, |c i| ≤ r)
    (hf : ∀ i ∈ s, ∀ k : ℕ, k ≤ n → |PowerSeries.coeff k (f i)| ≤ C * B ^ k * S ^ k) :
    |PowerSeries.coeff n (∏ i ∈ s, complexityShift (c i) (f i) *
      ((1 - PowerSeries.C (c i) * PowerSeries.X : Series)⁻¹) ^ a i)| ≤
      (Real.exp 1 * (2 * C) ^ 3) ^ r * (2 * B) ^ n * S ^ n := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hb := real_shifted_product_single_weight_bound s f (fun _ => coefficientGeometricSeries C B) c a
    r S n L (Nat.cast_nonneg _) hS ha (by omega) hc
    (by intro i hi k; simp only [coefficientGeometricSeries, PowerSeries.coeff_mk]; positivity)
    (by intro i hi k hk; simpa only [coefficientGeometricSeries, PowerSeries.coeff_mk, mul_comm, mul_left_comm, mul_assoc] using hf i hi k hk)
  have hmaj : (∏ _i ∈ s, coefficientGeometricSeries C B) = coefficientGeometricSeries C B ^ s.card := by simp
  rw [hmaj] at hb
  have hcoeff := geometric_majorant_power_coefficient_bound C B hC hB s.card n
  have hpow : (2 * C) ^ (s.card + 1) ≤ ((2 * C) ^ 3) ^ r := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) hcard
  have he : Real.exp (r : ℝ) = Real.exp 1 ^ r := by simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) r
  apply hb.trans
  calc
    _ ≤ Real.exp r * S ^ n * ((2 * C) ^ (s.card + 1) * (2 * B) ^ n) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ ≤ Real.exp r * S ^ n * (((2 * C) ^ 3) ^ r * (2 * B) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = _ := by rw [he, mul_pow]; ring

#print axioms real_shifted_product_single_weight_bound
#print axioms geometric_majorant_power_coefficient_bound
#print axioms real_shifted_product_geometric_prefix_bound
end WP.HigherOrder.V5
