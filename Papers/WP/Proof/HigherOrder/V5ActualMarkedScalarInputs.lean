import Papers.WP.Proof.HigherOrder.V5ActualRecursiveGevreyOne

/-! The genuine complete C2 theorem supplies the scalar estimates used in
actual inversion and logarithmic transport. No scalar-error premise remains. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_all_scalar_remainders_single_weight (P : PsiTheory) :
    ∃ C B M : ℝ, 0 < C ∧ 0 < B ∧ 0 ≤ M ∧
      ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCorrection P g p Y - ∑ j ∈ Finset.range L, cuspCoefficient P Y p j / (complexity g p : ℝ) ^ j| +
      |genusCorrection P g p Y - ∑ j ∈ Finset.range L, genusCoefficient P Y p j / (complexity g p : ℝ) ^ j| ≤
        C * B ^ L * ((p : ℝ) + M * L) ^ L / (complexity g p : ℝ) ^ L := by
  obtain ⟨_K, _A₀, hρ, _hK, _hA₀, _hw, _hA⟩ := selected_actual_kernel_geometric_bounds
  have hlog : 0 < Real.log mergerKernelRadius := Real.log_pos hρ
  obtain ⟨C, B, m, hC, hB, _hm, _hp, hs⟩ := actual_recursive_gevrey_one_remainders P
    (Real.log mergerKernelRadius / 2) (by linarith) (by linarith)
  refine ⟨C, B, m, hC, hB, Nat.cast_nonneg _, ?_⟩
  intro g p hp hstable L hL Y hY
  simpa only [Nat.cast_add, Nat.cast_mul] using hs g p hp hstable L hL Y hY

end WP.HigherOrder.V5
