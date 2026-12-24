import Papers.WP.Proof.Analysis.PainleveFirstOrderRecurrence
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

/-- The original normalization converts any uniform bound into a Gamma bound
for the actual scaled coefficients, with the same fixed positive scale. -/
theorem painleveScaledCoefficient_abs_le (M : ℝ)
    (hM : ∀ n, |External.normalizedZeroInstanton n| ≤ M) (j : ℕ) (hj : 1 ≤ j) :
    |painleveScaledCoefficient j| ≤ M / painleveNormalizationScale *
      Real.Gamma (2 * (j : ℝ) - 1 / 2) := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hg : 0 < Real.Gamma (2 * (j : ℝ) - 1 / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have ht := painleve_normalization_pos
  calc
    |painleveScaledCoefficient j| = |External.normalizedZeroInstanton j| *
        Real.Gamma (2 * (j : ℝ) - 1 / 2) / painleveNormalizationScale := by
      rw [normalizedZeroInstanton_eq_scaled, abs_div, abs_mul, abs_of_pos ht, abs_of_pos hg]
      rw [div_mul_cancel₀ _ hg.ne', mul_div_cancel_left₀ _ ht.ne']
    _ ≤ M * Real.Gamma (2 * (j : ℝ) - 1 / 2) / painleveNormalizationScale := by gcongr; exact hM j
    _ = _ := by ring

/-- Every convergent normalized actual coefficient sequence is uniformly
bounded, including its finitely many small genera. -/
theorem normalizedZeroInstanton_bounded_of_tendsto
    (h : Tendsto External.normalizedZeroInstanton atTop (𝓝 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, |External.normalizedZeroInstanton n| ≤ M := by
  obtain ⟨M, hM, hb⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_pos_norm_le
  exact ⟨M, hM, fun n => by simpa only [Real.norm_eq_abs] using hb _ ⟨n, rfl⟩⟩

/-- Transfer a Gamma convolution bound to the interior term of the actual
Painlevé recurrence. The hypothesis is the separate classical Gamma estimate. -/
theorem painleveInteriorError_abs_le_of_gamma_convolution (M : ℝ) (_hMpos : 0 ≤ M)
    (hM : ∀ n, |External.normalizedZeroInstanton n| ≤ M) (n : ℕ) (hn : 4 ≤ n)
    (hconv : (∑ j ∈ Finset.Icc 2 (n - 1),
      Real.Gamma (2 * (j : ℝ) - 1 / 2) *
        Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2)) /
        Real.Gamma (2 * (n : ℝ) + 3 / 2) ≤ Real.Gamma (7 / 2) / (n : ℝ)^3) :
    |painleveInteriorError n| ≤
      (M^2 / (2 * painleveNormalizationScale) * Real.Gamma (7 / 2)) / (n : ℝ)^3 := by
  have ht := painleve_normalization_pos
  have hg : 0 < Real.Gamma (2 * (n : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsum : |∑ j ∈ Finset.Icc 2 (n - 1),
      painleveScaledCoefficient j * painleveScaledCoefficient (n + 1 - j)| ≤
      (M / painleveNormalizationScale)^2 * ∑ j ∈ Finset.Icc 2 (n - 1),
        Real.Gamma (2 * (j : ℝ) - 1 / 2) *
          Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 2 (n - 1),
          |painleveScaledCoefficient j * painleveScaledCoefficient (n + 1 - j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hj, hjn⟩ := Finset.mem_Icc.mp hj
        have hj' : 1 ≤ j := by omega
        have hk : 1 ≤ n + 1 - j := by omega
        rw [abs_mul]
        calc
          _ ≤ (M / painleveNormalizationScale * Real.Gamma (2 * (j : ℝ) - 1 / 2)) *
              (M / painleveNormalizationScale * Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2)) := by
            exact mul_le_mul (painleveScaledCoefficient_abs_le M hM j hj')
              (painleveScaledCoefficient_abs_le M hM _ hk) (abs_nonneg _)
              (le_trans (abs_nonneg _) (painleveScaledCoefficient_abs_le M hM j hj'))
          _ = _ := by ring
  unfold painleveInteriorError
  rw [abs_mul, abs_of_pos (div_pos ht (mul_pos (by norm_num) hg))]
  calc
    _ ≤ painleveNormalizationScale / (2 * Real.Gamma (2 * (n : ℝ) + 3 / 2)) *
        ((M / painleveNormalizationScale)^2 * ∑ j ∈ Finset.Icc 2 (n - 1),
          Real.Gamma (2 * (j : ℝ) - 1 / 2) *
            Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2)) := by gcongr
    _ = M^2 / (2 * painleveNormalizationScale) *
        ((∑ j ∈ Finset.Icc 2 (n - 1), Real.Gamma (2 * (j : ℝ) - 1 / 2) *
          Real.Gamma (2 * ((n + 1 - j : ℕ) : ℝ) - 1 / 2)) /
          Real.Gamma (2 * (n : ℝ) + 3 / 2)) := by field_simp
    _ ≤ M^2 / (2 * painleveNormalizationScale) * (Real.Gamma (7 / 2) / (n : ℝ)^3) :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = _ := by ring

end WP.Analysis
