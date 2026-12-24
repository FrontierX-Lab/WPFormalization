import Papers.WP.Proof.HigherOrder.V5ExponentialLinearKernel
import Papers.WP.Proof.HigherOrder.PositiveSeriesBounds
import Papers.WP.Proof.HigherOrder.RationalMajorantAlgebra

set_option autoImplicit false

/-! The separating shift is estimated jointly. It is essential to collect the
denominator exponents before spending the parent order weight. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma inverse_linear_pow_coeff_nonnegative (r : ℝ) (hr : 0 ≤ r) (a q : ℕ) :
    0 ≤ PowerSeries.coeff q (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a) := by
  by_cases ha : a = 0
  · subst a
    simp only [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  rw [inverse_linear_pow_coeff _ _ _ (by omega)]
  positivity

lemma complex_inverse_linear_pow_norm_le_real (c : ℂ) (r : ℝ) (hc : ‖c‖ ≤ r) (a q : ℕ) :
    ‖PowerSeries.coeff q (((1 - C c * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a)‖ ≤
      PowerSeries.coeff q (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a) := by
  by_cases ha : a = 0
  · subst a
    simp only [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  rw [complex_inverse_linear_pow_coeff _ _ _ (by omega), norm_mul, norm_pow,
    Complex.norm_natCast, inverse_linear_pow_coeff _ _ _ (by omega)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc _) (Nat.cast_nonneg _)

lemma complex_shift_coeff_norm_le_real (c : ℂ) (r : ℝ) (hc : ‖c‖ ≤ r)
    (f : PowerSeries ℂ) (F : WP.HigherOrder.Series) (n : ℕ)
    (hf : ∀ i : ℕ, i ≤ n → ‖PowerSeries.coeff i f‖ ≤ PowerSeries.coeff i F) :
    ‖PowerSeries.coeff n (ComplexCanonical.complexityShift c f)‖ ≤
      PowerSeries.coeff n (complexityShift r F) := by
  unfold ComplexCanonical.complexityShift ComplexCanonical.shiftVariable
  rw [complex_shift_coeff_sum, complexityShift_coeff_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  rw [norm_mul]
  exact mul_le_mul (hf i hin) (complex_inverse_linear_pow_norm_le_real c r hc i (n - i))
    (norm_nonneg _) ((norm_nonneg _).trans (hf i hin))

lemma real_shift_coeff_nonnegative (r : ℝ) (hr : 0 ≤ r) (F : WP.HigherOrder.Series)
    (hF : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i F) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (complexityShift r F) := by
  rw [complexityShift_coeff_sum]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hF i) (inverse_linear_pow_coeff_nonnegative r hr _ _))

lemma real_coeff_le_shift (r : ℝ) (hr : 0 ≤ r) (F : WP.HigherOrder.Series)
    (hF : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i F) (n : ℕ) :
    PowerSeries.coeff n F ≤ PowerSeries.coeff n (complexityShift r F) := by
  rw [complexityShift_coeff_sum]
  have hb := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (n + 1)) =>
    mul_nonneg (hF i) (inverse_linear_pow_coeff_nonnegative r hr i (n - i)))
      (Finset.mem_range.mpr (show n < n + 1 by omega))
  have hz : PowerSeries.coeff 0 (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ n) = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  simpa only [Nat.sub_self, hz, mul_one] using hb

def shiftedRescaleHom (r S : ℝ) : WP.HigherOrder.Series →+* WP.HigherOrder.Series :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant r))).toRingHom.comp
    (PowerSeries.rescale S)

lemma shiftedRescaleHom_apply (r S : ℝ) (F : WP.HigherOrder.Series) :
    shiftedRescaleHom r S F = complexityShift r (PowerSeries.rescale S F) := by
  unfold shiftedRescaleHom
  change PowerSeries.substAlgHom
    (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant r)) (PowerSeries.rescale S F) = _
  rw [PowerSeries.coe_substAlgHom]
  rfl

lemma rescale_coeff_nonnegative (S : ℝ) (hS : 0 ≤ S) (F : WP.HigherOrder.Series)
    (hF : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i F) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (PowerSeries.rescale S F) := by
  rw [PowerSeries.coeff_rescale]
  exact mul_nonneg (pow_nonneg hS _) (hF n)

/-- A whole finite family of shifts is dominated before collecting denominator exponents. -/
lemma shifted_product_common_majorant {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℂ) (F : ι → WP.HigherOrder.Series) (c : ι → ℂ) (a : ι → ℕ)
    (r S : ℝ) (n : ℕ) (hr : 0 ≤ r) (hS : 0 ≤ S)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ r)
    (hF : ∀ i ∈ s, ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (F i))
    (hf : ∀ i ∈ s, ∀ k : ℕ, k ≤ n →
      ‖PowerSeries.coeff k (f i)‖ ≤ S ^ k * PowerSeries.coeff k (F i)) :
    ‖PowerSeries.coeff n (∏ i ∈ s, ComplexCanonical.complexityShift (c i) (f i) *
      ((1 - C (c i) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a i)‖ ≤
      PowerSeries.coeff n ((((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ (∑ i ∈ s, a i)) *
        complexityShift r (PowerSeries.rescale S (∏ i ∈ s, F i))) := by
  let J : ι → WP.HigherOrder.Series := fun i => shiftedRescaleHom r S (F i)
  let V : WP.HigherOrder.Series := (1 - C r * PowerSeries.X)⁻¹
  have hJ (i : ι) (hi : i ∈ s) (k : ℕ) : 0 ≤ PowerSeries.coeff k (J i) := by
    dsimp only [J]
    rw [shiftedRescaleHom_apply]
    exact real_shift_coeff_nonnegative r hr _ (rescale_coeff_nonnegative S hS _ (hF i hi)) k
  have hV (i : ι) (k : ℕ) : 0 ≤ PowerSeries.coeff k (V ^ a i) :=
    inverse_linear_pow_coeff_nonnegative r hr (a i) k
  have hprod := scaled_coeff_prod_bound s
    (fun i => ComplexCanonical.complexityShift (c i) (f i) *
      ((1 - C (c i) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a i)
    (fun i => J i * V ^ a i) 1 (by norm_num)
    (fun i hi => coeff_mul_nonneg (hJ i hi) (hV i)) n (by
      intro i hi k hk
      simp only [one_pow, one_mul]
      have hsh (l : ℕ) (hl : l ≤ k) :
          ‖PowerSeries.coeff l (ComplexCanonical.complexityShift (c i) (f i))‖ ≤ PowerSeries.coeff l (J i) := by
        dsimp only [J]
        rw [shiftedRescaleHom_apply]
        exact complex_shift_coeff_norm_le_real (c i) r (hc i hi) _ _ l (by
          intro q hq
          simpa only [PowerSeries.coeff_rescale] using hf i hi q (hq.trans (hl.trans hk)))
      have hinv (l : ℕ) (_hl : l ≤ k) :
          ‖PowerSeries.coeff l (((1 - C (c i) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a i)‖ ≤
            PowerSeries.coeff l (V ^ a i) := complex_inverse_linear_pow_norm_le_real _ _ (hc i hi) _ _
      simpa only [one_pow, one_mul] using scaled_coeff_mul_bound _ _ (J i) (V ^ a i)
        1 (by norm_num) k (hJ i hi) (hV i)
        (by simpa only [one_pow, one_mul] using hsh)
        (by simpa only [one_pow, one_mul] using hinv))
  simp only [one_pow, one_mul] at hprod
  have hreal : (∏ i ∈ s, J i * V ^ a i) = V ^ (∑ i ∈ s, a i) *
      complexityShift r (PowerSeries.rescale S (∏ i ∈ s, F i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have heq : (∏ i ∈ s, J i) = shiftedRescaleHom r S (∏ i ∈ s, F i) := by
      exact (map_prod (shiftedRescaleHom r S) F s).symm
    rw [heq, shiftedRescaleHom_apply]
    ring
  rw [hreal] at hprod
  exact hprod

/-- Exact extraction after one common shift and a whole inverse prefactor. -/
lemma inverse_prefactor_shift_coeff_sum (r : ℝ) (a n : ℕ) (f : WP.HigherOrder.Series) :
    PowerSeries.coeff n (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a * complexityShift r f) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f *
        PowerSeries.coeff (n - i) (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ (a + i)) := by
  let P : WP.HigherOrder.Series := ∑ i ∈ Finset.range (n + 1), C (PowerSeries.coeff i f) * PowerSeries.X ^ i
  have hag : AgreeBelow (n + 1) f P := by
    intro k hk
    simp [P, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hk]
  have hchange := ((AgreeBelow.refl (n + 1) (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a)).mul
    (hag.shift r)) n (by omega)
  rw [hchange]
  have hsubst : PowerSeries.HasSubst (shiftVariable r) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant r)
  have hpoly : complexityShift r P = ∑ i ∈ Finset.range (n + 1),
      C (PowerSeries.coeff i f) * shiftVariable r ^ i := by
    unfold complexityShift P
    rw [← PowerSeries.coe_substAlgHom hsubst, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul, map_pow, PowerSeries.coe_substAlgHom hsubst,
      PowerSeries.subst_C, PowerSeries.subst_X hsubst]
    rfl
  rw [hpoly, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hser : ((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a *
      (C (PowerSeries.coeff i f) * shiftVariable r ^ i) =
      C (PowerSeries.coeff i f) * (PowerSeries.X ^ i *
        ((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ (a + i)) := by
    unfold shiftVariable
    rw [mul_pow, pow_add]
    ring
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul' , if_pos hin]

/-- One exp(r) loss for the complete denominator, independent of the number of factors. -/
lemma inverse_prefactor_shift_single_weight_bound (r S : ℝ) (a n j : ℕ)
    (hr : 0 ≤ r) (hS : (j : ℝ) ≤ S) (ha : 1 ≤ a) (han : a + n ≤ j)
    (F : WP.HigherOrder.Series) (hF : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i F) :
    PowerSeries.coeff n (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ a *
      complexityShift r (PowerSeries.rescale S F)) ≤
      Real.exp r * S ^ n * PowerSeries.coeff n (geometricMajorant * F) := by
  rw [inverse_prefactor_shift_coeff_sum, mul_comm geometricMajorant F,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_rescale, geometricMajorant_coeff, mul_one]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hb := inverse_linear_pow_coeff_bound r r (a + i) (n - i) (by omega)
    (by rw [abs_of_nonneg hr])
  rw [abs_of_nonneg (inverse_linear_pow_coeff_nonnegative r hr _ _)] at hb
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  have htotal : ((a + i + (n - i) : ℕ) : ℝ) ≤ S :=
    (show ((a + i + (n - i) : ℕ) : ℝ) ≤ j by exact_mod_cast (show a + i + (n - i) ≤ j by omega)).trans hS
  have hd : PowerSeries.coeff (n - i) (((1 - C r * PowerSeries.X : WP.HigherOrder.Series)⁻¹) ^ (a + i)) ≤
      S ^ (n - i) * Real.exp r := by
    calc
      _ ≤ ((((a + i + (n - i) : ℕ) : ℝ) * r) ^ (n - i)) / ((n - i).factorial : ℝ) := hb
      _ ≤ (S * r) ^ (n - i) / ((n - i).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right htotal hr) _) (by positivity)
      _ = S ^ (n - i) * (r ^ (n - i) / ((n - i).factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp r hr _) (pow_nonneg hS0 _)
  calc
    _ ≤ (S ^ i * PowerSeries.coeff i F) * (S ^ (n - i) * Real.exp r) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_nonneg hS0 _) (hF i))
    _ = (S ^ i * S ^ (n - i)) * PowerSeries.coeff i F * Real.exp r := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]; ring

/-- The finite complex product spends a single parent weight at each total degree.
The denominator multiplicity and shift degree use one common order budget. -/
lemma shifted_product_single_weight_bound {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℂ) (F : ι → WP.HigherOrder.Series) (c : ι → ℂ) (a : ι → ℕ)
    (r S : ℝ) (n j : ℕ) (hr : 0 ≤ r) (hS : (j : ℝ) ≤ S)
    (ha : 1 ≤ ∑ i ∈ s, a i) (han : (∑ i ∈ s, a i) + n ≤ j)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ r)
    (hF : ∀ i ∈ s, ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (F i))
    (hf : ∀ i ∈ s, ∀ k : ℕ, k ≤ n →
      ‖PowerSeries.coeff k (f i)‖ ≤ S ^ k * PowerSeries.coeff k (F i)) :
    ‖PowerSeries.coeff n (∏ i ∈ s, ComplexCanonical.complexityShift (c i) (f i) *
      ((1 - C (c i) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ a i)‖ ≤
      Real.exp r * S ^ n * PowerSeries.coeff n (geometricMajorant * ∏ i ∈ s, F i) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  exact (shifted_product_common_majorant s f F c a r S n hr hS0 hc hF hf).trans
    (inverse_prefactor_shift_single_weight_bound r S (∑ i ∈ s, a i) n j hr hS ha han
      (∏ i ∈ s, F i) (coeff_prod_nonneg s F hF))

#print axioms complex_shift_coeff_norm_le_real
#print axioms shifted_product_common_majorant
#print axioms inverse_prefactor_shift_coeff_sum
#print axioms inverse_prefactor_shift_single_weight_bound
#print axioms shifted_product_single_weight_bound

end WP.HigherOrder.V5
