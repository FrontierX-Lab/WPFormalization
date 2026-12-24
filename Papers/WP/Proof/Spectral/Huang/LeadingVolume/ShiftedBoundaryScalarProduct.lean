import Papers.WP.Proof.Spectral.Huang.LeadingVolume.MarkedScalarCommonScale

/-! The actual boundary factor may carry an arbitrarily large length weight.
Multiplying by the bounded scalar factor preserves that weight. -/

noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP.HigherOrder PowerSeries Finset

theorem scalar_times_boundary_expansion (u b : ℝ) (F T : Series) (h R₀ R E : ℝ)
    (hh : 0 < h) (hR₀ : 0 ≤ R₀) (hr : R₀ ≤ R) (hSmall : R₀ ≤ h) (hE : 0 ≤ E)
    (J : ℕ) (hJ : 1 ≤ J) (hu : ScalarFiniteExpansionAt u F h R₀ J)
    (hb : ∀ j ≤ J, |PowerSeries.coeff j T| ≤ E*R^j)
    (hb' : ∀ k : ℕ, 1 ≤ k → k ≤ J →
      |b - truncationValue T k (1/h)| ≤ E*(R/h)^k) :
    (∀ j ≤ J, |PowerSeries.coeff j (T*F)| ≤ E*(4*R)^j) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ J →
      |b*u - truncationValue (T*F) k (1/h)| ≤ E*(4*R/h)^k) := by
  have hR : 0 ≤ R := hR₀.trans hr
  have hF (j : ℕ) (hj : j ≤ J) : |PowerSeries.coeff j F| ≤ R^j :=
    (hu.1 j hj).trans (pow_le_pow_left₀ hR₀ hr _)
  have hU : |u| ≤ 2 := by
    have hc : |PowerSeries.coeff 0 F| ≤ 1 := by simpa only [pow_zero] using hu.1 0 (by omega)
    have hTr : |u - PowerSeries.coeff 0 F| ≤ 1 := by
      have ht := hu.2 1 le_rfl hJ
      simp only [truncationValue, sum_range_one, pow_zero, mul_one, pow_one] at ht
      exact ht.trans ((div_le_one hh).mpr hSmall)
    have hTri := abs_add_le (u - PowerSeries.coeff 0 F) (PowerSeries.coeff 0 F)
    rw [sub_add_cancel] at hTri
    linarith
  constructor
  · intro j hj
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ ≤ ∑ i ∈ range (j+1), |PowerSeries.coeff i T * PowerSeries.coeff (j-i) F| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range (j+1), E*R^j := by
        apply sum_le_sum
        intro i hi
        have hi' : i ≤ j := by have := mem_range.mp hi; omega
        rw [abs_mul]
        refine (mul_le_mul (hb i (hi'.trans hj)) (hF (j-i) (by omega))
          (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi']
      _ = E * (((j:ℝ)+1)*R^j) := by simp; ring
      _ ≤ _ := by
        have hcount : (j:ℝ)+1 ≤ (4:ℝ)^j := by
          have h2 : (j:ℝ)+1 ≤ (2:ℝ)^j := by
            exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
          exact h2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcount (pow_nonneg hR _)) hE
  · intro k hk hkJ
    rw [exact_product_remainder_identity]
    have hHead : |(b-truncationValue T k (1/h))*u| ≤ (2:ℝ)*(E*(R/h)^k) := by
      rw [abs_mul]
      exact (mul_le_mul (hb' k hk hkJ) hU (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hTail (i : ℕ) (hi : i ∈ range k) :
        |PowerSeries.coeff i T*(1/h)^i*(u-truncationValue F (k-i) (1/h))| ≤ E*(R/h)^k := by
      have hi' := mem_range.mp hi
      have hTrue := (hu.2 (k-i) (by omega) (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr hh.le) _)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/h)^i)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (hb i (by omega)) (by positivity))
        hTrue (abs_nonneg _) (by positivity)).trans_eq ?_
      have hp : R^i * (1/h)^i = (R/h)^i := by rw [← mul_pow, mul_one_div]
      rw [mul_assoc E (R^i) ((1/h)^i), hp, mul_assoc, ← pow_add, Nat.add_sub_of_le hi'.le]
    have hcount : (k:ℝ)+2 ≤ (4:ℝ)^k := by
      have h₁ : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h₂ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      calc
        _ ≤ (2:ℝ)^k+(2:ℝ)^k := by linarith
        _ = (2:ℝ)^(k+1) := by rw [pow_succ]; ring
        _ ≤ _ := by
          rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2:ℝ)*(E*(R/h)^k) + ∑ _i ∈ range k, E*(R/h)^k :=
        add_le_add hHead ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hTail))
      _ = ((k:ℝ)+2)*(E*(R/h)^k) := by simp; ring
      _ ≤ E*(4*R/h)^k := by
        refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
        rw [mul_div_assoc, mul_pow]
        ring

end WP.V5.Spectral.LeadingPantsVolumeProof
