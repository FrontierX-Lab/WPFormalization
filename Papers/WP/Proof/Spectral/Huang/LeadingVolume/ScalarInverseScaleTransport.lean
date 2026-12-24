import Papers.WP.Proof.Analysis.GevreyOneShift
import Papers.WP.Proof.HigherOrder.ShiftRemainder

/-! Quantitative inverse-scale transport for a bounded affine translation
of the actual scalar expansion. -/

noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP.HigherOrder WP.Analysis PowerSeries Finset

/-- A finite coefficient bound at a positive scale remains in the same
coefficient class after a bounded affine translation. -/
theorem scalar_shift_coefficient_bound (f : Series) (c R : ℝ) (hR : 0 ≤ R)
    (hc : |c| ≤ R) (N : ℕ) (hf : ∀ j ≤ N, |PowerSeries.coeff j f| ≤ R^j) :
    ∀ n ≤ N, |PowerSeries.coeff n (complexityShift c f)| ≤ (4*R)^n := by
  intro n hn
  rw [complexityShift_coeff_sum]
  calc
    _ ≤ ∑ i ∈ range (n+1), |PowerSeries.coeff i f *
        PowerSeries.coeff (n-i) (((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹)^i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (n+1), (2 : ℝ)^n * R^n := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := by have := mem_range.mp hi; omega
      have hGeom : |PowerSeries.coeff (n-i)
          (((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹)^i)| ≤ (2 : ℝ)^n * R^(n-i) := by
        by_cases hi0 : i = 0
        · subst i
          by_cases hn0 : n = 0
          · subst n; simp
          · simpa only [pow_zero, PowerSeries.coeff_one, Nat.sub_zero, ite_eq_right hn0,
              abs_zero] using mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^n) (pow_nonneg hR n)
        · rw [inverse_linear_pow_coeff c i (n-i) (by omega), abs_mul, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hbin : (Nat.choose (i + (n-i) - 1) (n-i) : ℝ) ≤ (2 : ℝ)^n := by
            exact_mod_cast (Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by omega) (show i + (n-i) - 1 ≤ n by omega))
          exact mul_le_mul hbin (pow_le_pow_left₀ (abs_nonneg _) hc _) (pow_nonneg (abs_nonneg _) _)
            (by positivity)
      rw [abs_mul]
      refine (mul_le_mul (hf i (hin.trans hn)) hGeom (abs_nonneg _) (pow_nonneg hR _)).trans_eq ?_
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hin]
    _ = ((n : ℝ) + 1) * ((2 : ℝ)^n * R^n) := by simp
    _ ≤ (4*R)^n := by
      have hn2 : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right hn2 (by positivity)).trans_eq ?_
      simp only [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num]
      ring

/-- The same scalar value may be truncated at the translated scale.
Its absolute remainder still has one factorial at each order. -/
theorem scalar_shift_truncation_bound (f : Series) (u c C B h : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B) (hc : |c| ≤ 1)
    (hCoeff : ∀ j, |PowerSeries.coeff j f| ≤ C * B^j * (j.factorial : ℝ))
    (J : ℕ) (hJ : 1 ≤ J) (hWin : 8 * (B + 2) * (J : ℝ) ≤ h)
    (hError : |u - truncationValue f J (1 / (h-c))| ≤
      C * B^J * (J.factorial : ℝ) / (h-c)^J) :
    |u - truncationValue (complexityShift c f) J (1/h)| ≤
      (5*C) * (4 * (B+2) * Real.exp 1)^J * (J.factorial : ℝ) / h^J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hh : 0 < h := (show 0 < 8 * (B + 2) * (J : ℝ) by positivity).trans_le hWin
  have hcu : c ≤ 1 := (le_abs_self _).trans hc
  have hh2 : 2 ≤ h := by
    nlinarith only [hWin, hB, hJ', mul_nonneg hB.le (show 0 ≤ (J : ℝ) by positivity)]
  have hu : 0 < h-c := by linarith
  have hhalf : h/2 ≤ h-c := by linarith
  have hT : 8 * (B+|c|+1) * (((J-1:ℕ):ℝ)+1) ≤ h := by
    rw [show (((J-1:ℕ):ℝ)+1) = (J:ℝ) by exact_mod_cast Nat.sub_add_cancel hJ]
    have h1 : 8 * (B+|c|+1) ≤ 8 * (B+2) := by linarith
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hWin
  have hShift := shifted_truncated_polynomial_real_remainder f c C B hC hB hCoeff
    (J-1) h hh hu hT
  have hTrunc (F : Series) (r : ℝ) :
      inversePowerTruncation F (J-1) r = truncationValue F J (1/r) := by
    simp only [inversePowerTruncation, truncationValue, Nat.sub_add_cancel hJ, div_pow,
      one_pow, mul_one_div]
  rw [hTrunc, hTrunc, Nat.sub_add_cancel hJ] at hShift
  have hR : |u - truncationValue f J (1/(h-c))| ≤
      C * (4*(B+2)*Real.exp 1)^J * (J.factorial : ℝ) / h^J := by
    refine hError.trans ?_
    have hB' : 2*B ≤ 4*(B+2)*Real.exp 1 := by
      have hE : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have he := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4 * (B+2) by positivity)
      linarith
    calc
      _ ≤ C * B^J * (J.factorial : ℝ) / (h/2)^J :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) _)
          (pow_le_pow_left₀ (by positivity) hhalf _)
      _ = C * (2*B)^J * (J.factorial : ℝ) / h^J := by
        simp only [mul_pow, div_pow]
        field_simp
      _ ≤ _ := by gcongr
  have hU : 4*(B+|c|+1)*Real.exp 1 ≤ 4*(B+2)*Real.exp 1 := by
    have hL : B + |c| + 1 ≤ B + 2 := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 4)) (Real.exp_pos _).le
  have hShift' := hShift.trans (show
      4*C*(4*(B+|c|+1)*Real.exp 1)^J*(J.factorial:ℝ)/h^J ≤
      (4*C)*(4*(B+2)*Real.exp 1)^J*(J.factorial:ℝ)/h^J by gcongr)
  exact ((abs_sub_le _ _ _).trans (add_le_add hR hShift')).trans_eq (by ring)


/-- The actual scalar denominator introduced by an affine change of inverse
scale, with the same genuine inverse-linear formal coefficients. -/
theorem physical_affine_unit_truncation (h c : ℝ) (hh : 2 ≤ h) (hc : |c| ≤ 1)
    (J : ℕ) (hJ : 1 ≤ J) :
    |1/(1 - c/h) -
      truncationValue ((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹) J (1/h)| ≤
        (4/h)^J := by
  have hh0 : 0 < h := by linarith
  have hch : |c / h| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hh0]
    exact (div_le_div_of_nonneg_right hc hh0.le).trans (one_div_le_one_div_of_le (by norm_num) hh)
  have hz : |c / h| < 1 := hch.trans_lt (by norm_num)
  have ht := inverse_one_sub_truncation_error 1 J (by omega) (c / h) hz
  have hsum : truncationValue ((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹) J (1/h) =
      ∑ i ∈ range J, (((1 : ℕ) + i - 1).choose i : ℝ) * (c/h)^i := by
    unfold truncationValue
    apply sum_congr rfl
    intro i _
    rw [← pow_one ((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹),
      inverse_linear_pow_coeff c 1 i (by omega), div_pow, one_pow, mul_one_div]
    ring
  simp only [pow_one] at ht
  rw [hsum]
  refine ht.trans ?_
  have hNat : 1 + J - 1 = J := by omega
  rw [hNat, Nat.choose_self, Nat.cast_one, one_mul]
  have hden : (1 / 2 : ℝ) ≤ 1 - |c/h| := by linarith
  have hBase : |c/h| ≤ 1/h := by
    rw [abs_div, abs_of_pos hh0]
    exact div_le_div_of_nonneg_right hc hh0.le
  calc
    _ ≤ (1/h)^J / (1/2 : ℝ)^(1+J) := by
      exact div_le_div₀ (pow_nonneg (show 0 ≤ 1/h by positivity) _)
        (pow_le_pow_left₀ (abs_nonneg _) hBase _) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hden _)
    _ = ((2 : ℝ)^(1+J))/h^J := by
      rw [div_pow, one_pow, div_pow, one_pow]
      simp only [div_eq_mul_inv, one_mul, inv_inv]
      ring
    _ ≤ _ := by
      rw [div_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega : 1 + J ≤ 2 * J)) (by positivity)

end WP.V5.Spectral.LeadingPantsVolumeProof
