import Papers.WP.Proof.HigherOrder.V5ActualRecursiveGevreyOne

/-! Genuine C2 supplies the actual exponential-degree profile remainder in
an internally chosen positive weight below both the kernel radius and log2.
This is the input required by the actual unmarked dilaton moment argument. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma actual_all_profile_remainders_small_weight (P : PsiTheory) :
    ∃ σ C B M : ℝ, 0 < σ ∧ σ < Real.log 2 ∧ 0 < C ∧ 0 < B ∧ 0 ≤ M ∧
      ∀ (g : ℕ) (d : List ℕ), 1 ≤ d.length → Stable g d.length →
        1 ≤ complexity g d.length → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |profile P g d Y -
          ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ)^j| ≤
          C * B^L * ((d.length : ℝ) + M*L)^L / (complexity g d.length : ℝ)^L *
            Real.exp (σ * (d.sum : ℝ)) := by
  obtain ⟨_K, _A₀, hρ, _hK, _hA₀, _hw, _hA⟩ := selected_actual_kernel_geometric_bounds
  have hlog : 0 < Real.log mergerKernelRadius := Real.log_pos hρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let σ : ℝ := min (Real.log mergerKernelRadius / 2) (Real.log 2 / 2)
  have hσ : 0 < σ := lt_min (by linarith) (by linarith)
  have hσρ : σ < Real.log mergerKernelRadius := by
    have hm := min_le_left (Real.log mergerKernelRadius / 2) (Real.log 2 / 2)
    dsimp only [σ]
    linarith
  have hσ2 : σ < Real.log 2 := by
    have hm := min_le_right (Real.log mergerKernelRadius / 2) (Real.log 2 / 2)
    dsimp only [σ]
    linarith
  obtain ⟨C, B, m, hC, hB, _hm, hp, _hs⟩ := actual_recursive_gevrey_one_remainders P σ hσ hσρ
  refine ⟨σ, C, B, m, hσ, hσ2, hC, hB, Nat.cast_nonneg _, ?_⟩
  intro g d hd hstable _hh L hL Y hY
  simpa only [Nat.cast_add, Nat.cast_mul] using hp g d hd hstable L hL Y hY

end WP.HigherOrder.V5
