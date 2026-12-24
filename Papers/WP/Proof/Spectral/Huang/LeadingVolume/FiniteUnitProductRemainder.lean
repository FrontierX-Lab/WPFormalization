import Papers.WP.Proof.HigherOrder.FiniteRemainderAlgebra

/-! A finite family of scalar expansions can be multiplied with an order
scale linear in the number of factors. -/
noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP.HigherOrder PowerSeries Finset

private theorem sum_powers_range_le (A : ℝ) (hA : 1 ≤ A) (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ range k, A^j ≤ (k : ℝ) * A^(k-1) := by
  calc
    _ ≤ ∑ _j ∈ range k, A^(k-1) := sum_le_sum fun j hj =>
      pow_le_pow_right₀ hA (by have := mem_range.mp hj; omega)
    _ = _ := by simp

private theorem unit_product_step (A : ℝ) (hA : 1 ≤ A) (k : ℕ) (hk : 1 ≤ k) :
    A^k + (2 * (k : ℝ)) * A^(k-1) ≤ (A + 2)^k := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hTwo : 0 ≤ (2 : ℝ) / A := div_nonneg (by norm_num) hA0.le
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2 / A by linarith) k
  have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg hA0.le k)
  have hpow : (1 + 2 / A)^k * A^k = (A + 2)^k := by
    rw [← mul_pow]
    congr 1
    field_simp [hA0.ne']
  rw [hpow] at hmul
  apply le_trans _ hmul
  have hAk : A^k = A^(k - 1) * A := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hAk]
  field_simp [hA0.ne'] <;> ring_nf <;> norm_num

/-- The finite product of actual scalars preserves the expansion,
with a single linear factor-count loss in each order. -/
theorem finite_product_remainder (u : ℕ → ℝ) (f : ℕ → PowerSeries ℝ)
    (R t : ℝ) (hR : 0 ≤ R) (ht : 0 ≤ t) (m N : ℕ)
    (huw : (1 + 2 * (m : ℝ)) * (R * t) ≤ 1)
    (hcoeff : ∀ i < m, ∀ j ≤ N, |PowerSeries.coeff j (f i)| ≤ R ^ j)
    (herr : ∀ i < m, ∀ k : ℕ, 1 ≤ k → k ≤ N →
      |u i - truncationValue (f i) k t| ≤ (R*t)^k) :
    (∀ j ≤ N, |PowerSeries.coeff j (∏ i ∈ range m, f i)| ≤ ((1 + 2 * (m : ℝ)) * R)^j) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ N →
      |(∏ i ∈ range m, u i) - truncationValue (∏ i ∈ range m, f i) k t| ≤
        ((1 + 2 * (m : ℝ)) * (R*t))^k) := by
  induction m with
  | zero =>
    constructor
    · intro j hj
      by_cases h : j = 0
      · simp [h]
      · simpa only [range_zero, prod_empty, PowerSeries.coeff_one, ite_eq_right h,
          abs_zero, Nat.cast_zero, mul_zero, add_zero, one_mul] using pow_nonneg hR j
    · intro k hk _
      rw [range_zero, prod_empty, prod_empty, truncationValue_one _ hk, sub_self, abs_zero]
      positivity
  | succ m ih =>
    let A : ℝ := 1 + 2 * (m : ℝ)
    let w := R * t
    let F := ∏ i ∈ range m, f i
    let U := ∏ i ∈ range m, u i
    have hA : 1 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    have hw : 0 ≤ w := mul_nonneg hR ht
    have hAw : A * w ≤ 1 := by
      refine le_trans ?_ huw
      apply mul_le_mul_of_nonneg_right _ hw
      simp only [A, Nat.cast_succ]
      linarith
    obtain ⟨hcoef, herror⟩ := ih hAw (fun i hi => hcoeff i (by omega))
      (fun i hi => herr i (by omega))
    have hf := hcoeff m (by omega)
    have hu := herr m (by omega)
    have heq : 1 + 2 * ((m+1:ℕ):ℝ) = A + 2 := by push_cast; unfold A; ring
    constructor
    · intro j hj
      rw [prod_range_succ, ← show F = ∏ i ∈ range m, f i from rfl, heq]
      by_cases h0 : j = 0
      · subst j
        have hF0 : |PowerSeries.constantCoeff F| ≤ 1 := by
          simpa only [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero] using hcoef 0 (by omega)
        have hf0 : |PowerSeries.constantCoeff (f m)| ≤ 1 := by
          simpa only [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero] using hf 0 (by omega)
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, abs_mul, pow_zero]
        exact (mul_le_mul hF0 hf0 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hj1 : 1 ≤ j := by omega
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      calc
        _ ≤ ∑ i ∈ range (j+1), |PowerSeries.coeff i F * PowerSeries.coeff (j-i) (f m)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range (j+1), A^i * R^j := by
          apply sum_le_sum
          intro i hi
          have hij : i ≤ j := by have := mem_range.mp hi; omega
          rw [abs_mul]
          refine (mul_le_mul (hcoef i (hij.trans hj)) (hf (j-i) (by omega))
            (abs_nonneg _) (by positivity)).trans_eq ?_
          change (A*R)^i * R^(j-i) = _
          rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hij]
        _ = (∑ i ∈ range j, A^i) * R^j + A^j * R^j := by
          rw [sum_range_succ, sum_mul]
        _ ≤ ((A + 2) * R)^j := by
          rw [mul_pow, ← add_mul]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR j)
          have hs := sum_powers_range_le A hA j hj1
          have h := unit_product_step A hA j hj1
          nlinarith only [hs, h, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (pow_nonneg hA0 (j-1))]
    · intro k hk hkN
      rw [prod_range_succ, prod_range_succ, ← show F = ∏ i ∈ range m, f i from rfl,
        ← show U = ∏ i ∈ range m, u i from rfl, heq]
      have hu₁ : |u m| ≤ 1 + w := by
        have hu' := hu 1 (by omega) (by omega)
        simp only [truncationValue, sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff,
          pow_zero, mul_one, pow_one] at hu'
        have hf0 : |PowerSeries.constantCoeff (f m)| ≤ 1 := by
          simpa only [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero] using hf 0 (by omega)
        have hb := abs_add_le (u m - PowerSeries.constantCoeff (f m))
          (PowerSeries.constantCoeff (f m))
        rw [sub_add_cancel] at hb
        linarith
      have hterm (j : ℕ) (hj : j ∈ range k) :
          |PowerSeries.coeff j F * t^j * (u m - truncationValue (f m) (k-j) t)| ≤
            A^j * w^k := by
        have hj' := mem_range.mp hj
        have h1 : 1 ≤ k-j := by omega
        have h2 : k-j ≤ N := by omega
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht j)]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right (hcoef j (by omega)) (pow_nonneg ht j))
          (hu (k-j) h1 h2) (abs_nonneg _) (by positivity)).trans_eq ?_
        change (A * R)^j * t^j * w^(k-j) = _
        rw [← mul_pow, mul_assoc, mul_pow, mul_assoc, ← pow_add,
          Nat.add_sub_of_le (by omega : j ≤ k)]
      have hmain : |(U - truncationValue F k t) * u m| ≤ (A*w)^k * (1 + w) := by
        rw [abs_mul]
        exact mul_le_mul (herror k hk hkN) hu₁ (abs_nonneg _) (by positivity)
      rw [exact_product_remainder_identity]
      refine ((abs_add_le _ _).trans (add_le_add hmain
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)))).trans ?_
      have hcap : A^k * w ≤ A^(k-1) := by
        calc
          _ = A^(k-1) * (A*w) := by
            conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
            ring
          _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hA0 _) hAw
      have hs := sum_powers_range_le A hA k hk
      have h := unit_product_step A hA k hk
      have hfin : A^k * (1+w) + ∑ j ∈ range k, A^j ≤ (A+2)^k := by
        have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith only [hcap, hs, h,
          mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (pow_nonneg hA0 (k-1))]
      rw [← sum_mul, mul_pow, mul_pow]
      convert mul_le_mul_of_nonneg_right hfin (pow_nonneg hw k) using 1
      all_goals simp only [w, mul_pow] <;> ring

end WP.V5.Spectral.LeadingPantsVolumeProof
