import Papers.WP.Proof.HigherOrder.V5ActualHandleCoordinateRow

/-! Both retained linear branches share one uniform choice of sigma, M and
geometric error constants. This does not include separating or scalar rows. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma exponential_remainder_convolution_mono (B B' : ℝ) (hB : 0 ≤ B) (hBB' : B ≤ B')
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q) (L : ℕ) :
    E (L - 1) + (∑ i ∈ Finset.range (L - 1), B ^ i * E (L - 1 - i)) + B ^ L ≤
      E (L - 1) + (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) + B' ^ L := by
  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBB' i) (hE _)))) (pow_le_pow_left₀ hB hBB' L)

lemma actual_linear_coordinate_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
        ExponentialRemainderStage P M A σ₁ s q (E q)) →
      ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
      1 ≤ complexity g d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) < 1 / 2 →
      |mergerCoordinatePathResidual P g d Y L (1 / (complexity g d.length : ℝ)) +
        handleCoordinatePathResidual P g d Y L (1 / (complexity g d.length : ℝ))| ≤
        D * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L *
          Real.exp ((σ₁ + a) * d.sum) *
          (E (L - 1) + (∑ i ∈ Finset.range (L - 1), B ^ i * E (L - 1 - i)) + B ^ L) := by
  obtain ⟨Dm, Bm, Mm, hDm, hBm, hMm, hm⟩ := actual_merger_coordinate_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  obtain ⟨Dh, Bh, Mh, hDh, hBh, hMh, hh⟩ := actual_handle_coordinate_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  refine ⟨Dm + Dh, max Bm Bh, max Mm Mh, add_pos hDm hDh, hBm.trans (le_max_left _ _), hMm.trans (le_max_left _ _), ?_⟩
  intro M hM a ha haA L hL E hE hprev g d hd hs hc Y hY hsmall
  have hm0 : 0 ≤ M := by linarith [hMm.trans ((le_max_left _ _).trans hM)]
  have hZ0 : 0 ≤ exponentialOrderScale M a d.length L := exponentialOrderScale_nonneg hm0 ha _ _
  have hqm := exponential_remainder_convolution_mono Bm (max Bm Bh) (by linarith) (le_max_left _ _) E hE L
  have hqh := exponential_remainder_convolution_mono Bh (max Bm Bh) (by linarith) (le_max_right _ _) E hE L
  have hbM := (hm M ((le_max_left _ _).trans hM) a ha haA L hL E hE hprev g d hd hs hc Y hY hsmall).trans
    (mul_le_mul_of_nonneg_left hqm (by positivity))
  have hbH := (hh M ((le_max_right _ _).trans hM) a ha haA L hL E hE hprev g d hd hs hc Y hY hsmall).trans
    (mul_le_mul_of_nonneg_left hqh (by positivity))
  exact (abs_add_le _ _).trans ((add_le_add hbM hbH).trans_eq (by ring))

#print axioms exponential_remainder_convolution_mono
#print axioms actual_linear_coordinate_exponential_row
end WP.HigherOrder.V5
