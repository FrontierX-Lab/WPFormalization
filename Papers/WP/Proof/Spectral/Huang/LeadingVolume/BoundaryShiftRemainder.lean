import Papers.WP.Proof.HigherOrder.ShiftRemainder

/-! Affine transport of one finite truncation uses only a bound on the actual
genus shift. The coefficients may grow with the physical boundary lengths. -/

noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP.HigherOrder PowerSeries Finset

theorem inverse_scale_shift_error (F : Series) (h c R E : ℝ) (hh : 0 < h)
    (hc : |c| ≤ R) (hc' : 2*|c| ≤ h) (hE : 0 ≤ E) (J : ℕ) (hJ : 1 ≤ J)
    (hCoeff : ∀ j < J, |PowerSeries.coeff j F| ≤ E*R^j) :
    |truncationValue F J (1/(h-c)) - truncationValue (complexityShift c F) J (1/h)| ≤
      E*(8*R/h)^J := by
  have hR : 0 ≤ R := (abs_nonneg c).trans hc
  have hh' : 0 < h-c := by linarith [le_abs_self c]
  have hEq : (1/h)/(1-c*(1/h)) = 1/(h-c) := by
    field_simp [hh.ne', hh'.ne']
  rw [← hEq, exact_shift_truncation_defect]
  have hGeneral (i : ℕ) (hi : i < J) :
      |1/(1-c/h)^i -
        truncationValue (((1-PowerSeries.C c*PowerSeries.X : Series)⁻¹)^i) (J-i) (1/h)| ≤
          (4 : ℝ)^J *(R/h)^(J-i) := by
    by_cases hi0 : i=0
    · subst i
      rw [pow_zero, pow_zero, Nat.sub_zero, truncationValue_one _ hJ, div_one, sub_self, abs_zero]
      positivity
    have hi1 : 1 ≤ i := by omega
    let q := J-i
    have hhalf : |c/h| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hh]
      apply (div_le_iff₀ hh).mpr
      linarith
    have htail := inverse_one_sub_truncation_error i q hi1 (c/h) (hhalf.trans_lt (by norm_num))
    have htrunc : truncationValue (((1-PowerSeries.C c*PowerSeries.X : Series)⁻¹)^i) q (1/h) =
        ∑ j ∈ range q, (Nat.choose (i+j-1) j : ℝ)*(c/h)^j := by
      unfold truncationValue
      apply sum_congr rfl
      intro j _
      rw [inverse_linear_pow_coeff c i j hi1, div_pow, one_pow, div_pow]
      ring
    rw [htrunc]
    refine htail.trans ?_
    have hq : i+q=J := by unfold q; omega
    have hbin : (Nat.choose (i+q-1) q : ℝ) ≤ (2:ℝ)^J := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by omega) (by omega : i+q-1 ≤ J))
    have hD : (1/2:ℝ) ≤ 1-|c/h| := by linarith
    have hNum : |c/h| ≤ R/h := by
      rw [abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right hc hh.le
    rw [hq] at hbin
    rw [hq]
    calc
      _ ≤ ((2:ℝ)^J * (R/h)^q) / (1/2:ℝ)^J := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hbin (pow_le_pow_left₀ (abs_nonneg _) hNum _)
            (pow_nonneg (abs_nonneg _) _) (by positivity)) (by positivity)
          (pow_le_pow_left₀ (by norm_num) hD _)
      _ = (4:ℝ)^J * (R/h)^q := by
        have he : (2:ℝ)^J / (1/2:ℝ)^J = (4:ℝ)^J := by
          rw [← div_pow]
          norm_num
        calc
          _ = ((2:ℝ)^J / (1/2:ℝ)^J) * (R/h)^q := by ring
          _ = _ := by rw [he]
  have hEdge (i : ℕ) (hi : i ∈ range J) :
      |PowerSeries.coeff i F * (1/h)^i *
          (1/(1-c*(1/h))^i -
            truncationValue (((1-PowerSeries.C c*PowerSeries.X : Series)⁻¹)^i) (J-i) (1/h))| ≤
        E*(4*R/h)^J := by
    have hi' := mem_range.mp hi
    rw [mul_one_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/h)^i)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hCoeff i hi') (by positivity))
      (hGeneral i hi') (abs_nonneg _) (by positivity)).trans_eq ?_
    have hp : R^i * (1/h)^i = (R/h)^i := by rw [← mul_pow, mul_one_div]
    rw [mul_assoc E (R^i) ((1/h)^i), hp]
    have he : (R/h)^i * (R/h)^(J-i) = (R/h)^J := by rw [← pow_add, Nat.add_sub_of_le hi'.le]
    rw [show E*(R/h)^i*((4:ℝ)^J*(R/h)^(J-i)) =
      E*(4:ℝ)^J*((R/h)^i*(R/h)^(J-i)) by ring, he]
    rw [show (4*R/h:ℝ) = 4*(R/h) by ring, mul_pow]
    ring
  calc
    _ ≤ ∑ i ∈ range J, _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range J, E*(4*R/h)^J := sum_le_sum hEdge
    _ = (J:ℝ)*(E*(4*R/h)^J) := by simp
    _ ≤ _ := by
      have hNat : (J:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
      refine (mul_le_mul_of_nonneg_right hNat (by positivity)).trans_eq ?_
      rw [show (8*R/h:ℝ) = 2*(4*R/h) by ring, mul_pow]
      ring

end WP.V5.Spectral.LeadingPantsVolumeProof
