import Papers.WP.Proof.Analysis.UniformKernelMoments

/-! Real moments of the increments of the normalized kernel inverse. -/

noncomputable section
namespace WP

/-- Equation (2.7) for every real moment order, uniformly up to the critical parameter. -/
theorem uniform_kernel_real_moments :
    (∃ C : ℝ, ∀ Y ∈ Set.Icc 0 y₀,
      theta Y 0 = 1 ∧ Monotone (theta Y) ∧ ∀ l, theta Y l ≤ C ∧ 0 ≤ weight Y l) ∧
    (∀ q : ℝ, ∃ C : ℝ, ∀ Y ∈ Set.Icc 0 y₀,
      Summable (fun l : ℕ => (1 + (l : ℝ)) ^ q * weight Y l) ∧
      ∑' l : ℕ, (1 + (l : ℝ)) ^ q * weight Y l ≤ C) := by
  refine ⟨uniform_kernel_moments.1, ?_⟩
  intro q
  obtain ⟨n, hn⟩ := exists_nat_ge q
  obtain ⟨C, hC⟩ := uniform_kernel_moments.2 n
  refine ⟨C, ?_⟩
  intro Y hY
  obtain ⟨hs, hb⟩ := hC Y hY
  have hle (l : ℕ) :
      (1 + (l : ℝ)) ^ q * weight Y l ≤ (1 + (l : ℝ)) ^ n * weight Y l := by
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg Y hY l)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hn
  have ht : Summable (fun l : ℕ => (1 + (l : ℝ)) ^ q * weight Y l) :=
    Summable.of_nonneg_of_le
      (fun l => mul_nonneg (Real.rpow_nonneg (by positivity) _) (weight_nonneg Y hY l)) hle hs
  exact ⟨ht, (ht.tsum_le_tsum hle hs).trans hb⟩

end WP
