import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ScalarInverseScaleTransport

/-! Order-uniform finite estimates for a scalar elementary factor, after
normalizing its scale using a common marking budget. -/

noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP.HigherOrder PowerSeries

private theorem factorial_envelope_le_pow (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (j J : ℕ) (hj : 1 ≤ j) (hJ : j ≤ J) :
    C * B ^ j * (j.factorial : ℝ) ≤ ((C+1) * B * ((J : ℝ)+1))^j := by
  have hc1 : 1 ≤ C+1 := by linarith
  have hC' : C ≤ (C+1)^j := by
    refine le_trans (by linarith : C ≤ C+1) ?_
    simpa only [pow_one] using pow_le_pow_right₀ hc1 hj
  have hF : (j.factorial : ℝ) ≤ ((J : ℝ)+1)^j := by
    have hK : (j.factorial : ℝ) ≤ (j : ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
    have hN : (j : ℝ) ≤ J := by exact_mod_cast hJ
    exact hK.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
  simp only [mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC' (pow_nonneg hB _)) hF
    (Nat.cast_nonneg _) (by positivity)

def scalarFiniteOrderBudget (C B : ℝ) : ℝ :=
  4*(C+1)*B + (5*C+1)*(4*(B+2)*Real.exp 1) + 8*(B+2) + 4

/-- An elementary factor with single-factorial control has geometric
bounds through any prescribed finite order on the translated scale. -/
theorem scalar_factor_finite_expansion (u : ℝ) (F : Series) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B) (hF : PowerSeries.constantCoeff F = 1)
    (hCoeff : ∀ j, |PowerSeries.coeff j F| ≤ C * B ^ j * (j.factorial : ℝ)) :
    let D := scalarFiniteOrderBudget C B
    4 ≤ D ∧ ∀ h c : ℝ, |c| ≤ 1 → ∀ J : ℕ, 1 ≤ J →
      D * ((J : ℝ)+1) ≤ h →
      (∀ j ≤ J, |PowerSeries.coeff j (complexityShift c F)| ≤
        (D * ((J : ℝ)+1))^j) ∧
      ((∀ k : ℕ, 1 ≤ k → k ≤ J →
        |u - truncationValue F k (1/(h-c))| ≤ C * B^k * (k.factorial : ℝ) / (h-c)^k) →
      ∀ k : ℕ, 1 ≤ k → k ≤ J →
        |u - truncationValue (complexityShift c F) k (1/h)| ≤
          (D * ((J : ℝ)+1) / h)^k) := by
  let B' := 4*(B+2)*Real.exp 1
  let D := scalarFiniteOrderBudget C B
  have hB' : 0 < B' := by unfold B'; positivity
  have hD : 4 ≤ D := by
    unfold D scalarFiniteOrderBudget
    have h0 : 0 ≤ 4*(C+1)*B + (5*C+1)*B' + 8*(B+2) := by positivity
    linarith
  have hD0 : 0 ≤ D := by linarith
  refine ⟨hD, ?_⟩
  intro h c hc J hJ hWin
  let R := ((C+1)*B+1) * ((J : ℝ)+1)
  have hR1 : 1 ≤ R := by
    have hK : 0 ≤ (C+1)*B := by positivity
    have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    unfold R
    nlinarith only [hK, hJ0, mul_nonneg hK hJ0]
  have hcR : |c| ≤ R := hc.trans hR1
  have hCoeff' (j : ℕ) (hj : j ≤ J) : |PowerSeries.coeff j F| ≤ R^j := by
    by_cases hj0 : j = 0
    · simp only [hj0, PowerSeries.coeff_zero_eq_constantCoeff, hF, abs_one, pow_zero]
      exact le_rfl
    refine (hCoeff j).trans ((factorial_envelope_le_pow C B hC hB.le j J
      (by omega) hj).trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    unfold R
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have h4R : 4*R ≤ D*((J : ℝ)+1) := by
    have hd : 4*((C+1)*B+1) ≤ D := by
      unfold D scalarFiniteOrderBudget
      have h0 : 0 ≤ (5*C+1)*B' + 8*(B+2) := by positivity
      linarith
    unfold R
    convert mul_le_mul_of_nonneg_right hd (show 0 ≤ (J : ℝ)+1 by positivity) using 1
    ring
  constructor
  · intro j hj
    exact (scalar_shift_coefficient_bound F c R (by linarith) hcR J hCoeff' j hj).trans
      (pow_le_pow_left₀ (by positivity) h4R _)
  · intro hRem k hk hkJ
    have hh : 0 < h := (show 0 < D * ((J : ℝ)+1) by positivity).trans_le hWin
    have hDshift : 8*(B+2) ≤ D := by
      unfold D scalarFiniteOrderBudget
      have h0 : 0 ≤ 4*(C+1)*B + (5*C+1)*B' := by positivity
      linarith
    have hkWin : 8*(B+2)*(k : ℝ) ≤ h := by
      have hj : (k : ℝ) ≤ J := by exact_mod_cast hkJ
      exact (mul_le_mul hDshift (show (k : ℝ) ≤ (J : ℝ)+1 by linarith)
        (Nat.cast_nonneg _) hD0).trans hWin
    refine (scalar_shift_truncation_bound F u c C B h hC hB hc hCoeff k hk hkWin
      (hRem k hk hkJ)).trans ?_
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hh.le _)
    refine (factorial_envelope_le_pow (5*C) B' (by positivity) hB'.le k J hk hkJ).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have hD' : (5*C+1)*B' ≤ D := by
      unfold D scalarFiniteOrderBudget
      have h0 : 0 ≤ 4*(C+1)*B + 8*(B+2) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hD' (by positivity)

end WP.V5.Spectral.LeadingPantsVolumeProof
