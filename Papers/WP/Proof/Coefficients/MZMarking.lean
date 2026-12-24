import Papers.WP.Proof.Coefficients.MZDifference
import Papers.WP.Proof.Volumes.VolumeContraction
import Papers.WP.Proof.Statements.Coefficients

/-! The finite one-marking difference bound in the original volume normalization. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

theorem one_marking_difference (P : PsiTheory) (g k : ℕ)
    (hg : 1 ≤ g) (hk : 1 ≤ k) (hN : k < 3 * g - 2) :
    0 ≤ bracketB P g k - bracketB P g (k+1) ∧
    bracketB P g k - bracketB P g (k+1) ≤
      16 * (((k : ℝ)+1) * volumeModel P g 0 + (k : ℝ) * volumeModel P (g-1) 2) := by
  have hg' : 2 ≤ g := lt_of_le_of_ne hg (by omega)
  have he (j : ℕ) : bracketB P g j =
      (4:ℝ)^(dimension g 1) * normalized P g [j] 0 :=
    mixedBracket_eq_scaled_normalized_zero_contraction P g [j]
  have hv (a b : ℕ) : volumeModel P a b = (4:ℝ)^(dimension a b) * U P a b :=
    volumeModel_eq_scaled_normalized_zero_contraction P a b
  rw [he, he, ← mul_sub, hv, hv]
  obtain ⟨hl,hu⟩ := normalized_bound P hg' hk hN
  refine ⟨mul_nonneg (by positivity) hl,
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (4:ℝ)^(dimension g 1))).trans ?_⟩
  have hd : dimension g 1 = dimension (g-1) 2 + 2 := by unfold dimension; omega
  have hc : dimension g 0 = dimension (g-1) 2 + 1 := by unfold dimension; omega
  rw [hd, hc, pow_add, pow_add]
  linarith only [mul_nonneg (by positivity : 0 ≤ (4:ℝ)^(dimension (g-1) 2))
    (closed_nonneg P hg')]

end WP.Coefficients.MZ
