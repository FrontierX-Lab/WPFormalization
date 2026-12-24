import Papers.WP.Proof.HigherOrder.V5ActualAllOrderStages

/-! The complete all-stable/all-L actual remainder clause D37, at every
positive exponent below the same selected kernel radius. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

theorem actual_recursive_gevrey_one_remainders (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log mergerKernelRadius) :
    ∃ (C B : ℝ) (m : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ m ∧
      (∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
        ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |profile P g d Y - ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ) ^ j| ≤
          C * B ^ L * ((d.length + m * L : ℕ) : ℝ) ^ L / (complexity g d.length : ℝ) ^ L * Real.exp (σ * d.sum)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCorrection P g p Y - ∑ j ∈ Finset.range L, cuspCoefficient P Y p j / (complexity g p : ℝ) ^ j| +
        |genusCorrection P g p Y - ∑ j ∈ Finset.range L, genusCoefficient P Y p j / (complexity g p : ℝ) ^ j| ≤
          C * B ^ L * ((p + m * L : ℕ) : ℝ) ^ L / (complexity g p : ℝ) ^ L) := by
  obtain ⟨C, B, M, hC, hB, hM, _hMA, hstages⟩ := actual_all_order_exponential_stages P (σ / 4) (σ / 2) (σ / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  let m : ℕ := max 2 ⌈M / (σ / 2)⌉₊
  have hscale (p L : ℕ) : exponentialOrderScale M (σ / 2) p L ≤ ((p + m * L : ℕ) : ℝ) := by
    have hm : M / (σ / 2) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈M / (σ / 2)⌉₊))
    have ht := add_le_add (le_refl (p : ℝ)) (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) L))
    simpa only [exponentialOrderScale, Nat.cast_add, Nat.cast_mul, div_mul_eq_mul_div] using ht
  have hM0 : 0 ≤ M := by linarith
  have ha : 0 < σ / 2 := by linarith
  have hσsum : σ / 2 + σ / 2 = σ := by ring
  refine ⟨2 * C, B, m, by positivity, hB, le_max_left _ _, ?_, ?_⟩
  · intro g d hd hs L hL Y hY
    have hh : 1 ≤ complexity g d.length := by unfold Stable complexity at *; omega
    have hb := hstages L hL 0
    change ExponentialProfileRemainderBound P M (σ / 2) (σ / 2) L (C * B ^ L) at hb
    have ht := hb (σ / 2) ha le_rfl g d hd hs hh Y hY
    rw [hσsum] at ht
    have hZ0 := exponentialOrderScale_nonneg hM0 ha d.length L
    have hc := mul_le_mul (show C * B ^ L ≤ (2 * C) * B ^ L by nlinarith [pow_nonneg hB.le L])
      (pow_le_pow_left₀ hZ0 (hscale d.length L) L) (pow_nonneg hZ0 L) (by positivity : 0 ≤ (2 * C) * B ^ L)
    have hbound := ht.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) (Real.exp_pos _).le)
    simpa only [truncationValue_at_inverse, formalProfile, PowerSeries.coeff_mk] using hbound
  · intro g p hp hs L hL Y hY
    have hh : 1 ≤ complexity g p := by unfold Stable complexity at *; omega
    have hc := hstages L hL 1
    change ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M (σ / 2) L (C * B ^ L) at hc
    have hcb := hc (σ / 2) ha le_rfl g p trivial hp hs hh Y hY
    have hgb : |genusCorrection P g p Y - truncationValue (formalGenus P Y p) L (1 / (complexity g p : ℝ))| ≤
        (C * B ^ L) * exponentialOrderScale M (σ / 2) p L ^ L / (complexity g p : ℝ) ^ L := by
      by_cases hp1 : p = 1
      · have hg := hstages L hL 3
        change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => p = 1) M (σ / 2) L (C * B ^ L) at hg
        exact hg (σ / 2) ha le_rfl g p hp1 hp hs hh Y hY
      · have hg := hstages L hL 2
        change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => 2 ≤ p) M (σ / 2) L (C * B ^ L) at hg
        exact hg (σ / 2) ha le_rfl g p (by omega) hp hs hh Y hY
    have ht := add_le_add hcb hgb
    have hZ0 := exponentialOrderScale_nonneg hM0 ha p L
    have hpow := pow_le_pow_left₀ hZ0 (hscale p L) L
    have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * C * B ^ L by positivity)) (show 0 ≤ (complexity g p : ℝ) ^ L by positivity)
    have hfinal := ht.trans ((by convert he using 1; ring))
    simpa only [truncationValue_at_inverse, formalCusp, formalGenus, PowerSeries.coeff_mk] using hfinal

#print axioms actual_recursive_gevrey_one_remainders
end WP.HigherOrder.V5
