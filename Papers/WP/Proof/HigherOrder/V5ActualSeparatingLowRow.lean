import Papers.WP.Proof.HigherOrder.V5ActualSeparatingFixedLoss
import Papers.WP.Proof.HigherOrder.V5SeparatingCardinalityIdentity

/-! Sum all true retained separating losses. The minimum loss is two;
all error orders are strictly below L, on the single-power scale. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_separating_low_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ C B M₀ : ℝ, 0 < C ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ g t : ℕ, ∀ d : List ℕ, Stable g (d.length + 1) → 1 ≤ complexity g (d.length + 1) →
      exponentialOrderScale M a (d.length + 1) L / (complexity g (d.length + 1) : ℝ) < 1 / 2 →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      |recursiveSeparatingWeightedLow P g t L d Y -
        truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) t d) L (1 / (complexity g (d.length + 1) : ℝ))| ≤
        C * exponentialOrderScale M a (d.length + 1) L ^ L / (complexity g (d.length + 1) : ℝ) ^ L *
          Real.exp ((σ₁ + a) * (t :: d).sum) *
          ((∑ k ∈ Finset.range L, if 2 ≤ k then B ^ k * E (L - k) else 0) + B ^ L) := by
  obtain ⟨C, D, B, Mp, hC, hD, hB, hMp, hstep⟩ := actual_separating_fixed_loss_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  let B' := 2 * max (2 * D) B
  let M₀ := max Mp (2 * A)
  have hB' : 2 ≤ B' := by dsimp [B']; linarith [le_max_right (2 * D) B]
  refine ⟨C, B', M₀, hC, hB', hMp.trans (le_max_left _ _), ?_⟩
  intro M hM a ha haA L hL E hE hprev g t d hstable hh hsmall Y hY
  have hMpM : Mp ≤ M := (le_max_left _ _).trans hM
  have hAM : 2 * A ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 ≤ M := by linarith [hMp.trans hMpM]
  let Z := exponentialOrderScale M a (d.length + 1) L
  let h : ℝ := complexity g (d.length + 1)
  let F : ℕ → ℝ := fun r => D ^ r * ((∑ i ∈ Finset.range (L - r), B ^ i * E (L - r - i)) + B ^ (L - r))
  let K := C * Z ^ L / h ^ L * Real.exp ((σ₁ + a) * (t :: d).sum)
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast (show 0 < complexity g (d.length + 1) by omega)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF : ∀ r, 0 ≤ F r := by
    intro r
    dsimp [F]
    exact mul_nonneg (pow_nonneg hD.le _) (add_nonneg
      (Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _))) (by positivity))
  have hg := linear_weight_parent_genus_large g (d.length + 1) L M A a hAM ha haA hh hsmall
  rw [recursiveSeparatingWeightedLow_error_eq_card_of_genus P g t L d (by omega) Y hY hg]
  have hb : |separatingLowRemainder P g t L d Y| ≤
      K * (∑ j ∈ Finset.range L, ∑ s ∈ Finset.range (d.length + 1),
        if 2 ≤ 2 * j + s ∧ 2 * j + s < L then F (2 * j + s) else 0) := by
    dsimp only [separatingLowRemainder]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have hs' : s ≤ d.length := by have ht := Finset.mem_range.mp hs; omega
    by_cases ht : Stable j (s + 1) ∧ 2 ≤ 2 * j + s ∧ 2 * j + s < L
    · rw [ite_eq_left ht, ite_eq_left ht.2]
      have hb := hstep M hMpM a ha haA L hL E hE hprev g t d hstable hh hsmall Y hY j s hs' ht.1 ht.2.1 ht.2.2
      convert hb using 1; dsimp [K, F, Z, h]; ring
    · rw [ite_eq_right ht, abs_zero]
      apply mul_nonneg hK
      split_ifs
      · exact hF _
      · exact le_rfl
  apply hb.trans
  have hrect := finite_loss_rectangular_sum_bound 2 L (d.length + 1) (by omega) F hF
  have hrect' : K * (∑ j ∈ Finset.range L, ∑ s ∈ Finset.range (d.length + 1),
      if 2 ≤ 2 * j + s ∧ 2 * j + s < L then F (2 * j + s) else 0) ≤
      K * (∑ r ∈ Finset.range L, if 2 ≤ r then (2 * D) ^ r *
        ((∑ i ∈ Finset.range (L - r), B ^ i * E (L - r - i)) + B ^ (L - r)) else 0) := by
    have ht := mul_le_mul_of_nonneg_left hrect hK
    convert ht using 1
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs
    · dsimp [F]
      rw [mul_pow]
      ring
    · rfl
  exact hrect'.trans (mul_le_mul_of_nonneg_left
    (finite_strict_loss_geometric_convolution (2 * D) B (by positivity) (by linarith) 2 L E hE) hK)

#print axioms actual_separating_low_exponential_row
end WP.HigherOrder.V5
