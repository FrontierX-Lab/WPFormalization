import Papers.WP.Proof.HigherOrder.V5ScalarLossOneCompound
import Papers.WP.Proof.HigherOrder.KdVScalarRemainderStep

/-! Actual retained scalar ratios, including loss one, are specialized
from the proved product at the genuine zero-degree profile. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_scalar_ratio_single_weight
    (P : PsiTheory) (C B Mc σ₀ : ℝ) (hC : 1 ≤ C) (hB : 1 ≤ B) (hMc : 0 < Mc) (hσ₀ : 0 < σ₀)
    (hprof : ∀ i : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profileCoefficient P Y d i| ≤ C * B ^ i * (d.length + Mc * i) ^ i * Real.exp (σ₀ * d.sum))
    (hscalar : ∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i) :
    ∃ K : ℝ, 0 < K ∧ ∀ M A σ₁ a : ℝ, 0 < A → 2 * A ≤ M → Mc * A ≤ M → σ₀ ≤ σ₁ →
      0 < a → a ≤ A → ∀ g p j s L : ℕ, j ≤ g → s < p → Stable (g - j) (p - s) →
      1 ≤ 2 * j + s → 2 * j + s < L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      2 * ((2 * j + s : ℕ) : ℝ) ≤ (complexity g p : ℝ) →
      (L : ℝ) / (complexity g p : ℝ) ≤ 1 → ∀ E : ℕ → ℝ, (∀ m, 0 ≤ E m) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st q (E q)) →
      |W P (g - j) (p - s) Y / W P g p Y -
        truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s) L (1 / (complexity g p : ℝ))| ≤
        K ^ (2 * j + s) * exponentialOrderScale M a p L ^ (L - (2 * j + s)) /
          (complexity g p : ℝ) ^ L *
          ((∑ i ∈ Finset.range (L - (2 * j + s)), (8 * B) ^ i * E (L - (2 * j + s) - i)) + (8 * B) ^ (L - (2 * j + s))) := by
  obtain ⟨K, hK, hprod⟩ := actual_large_component_profile_single_weight_loss_one P C B Mc σ₀ hC hB hMc hσ₀ hprof hscalar
  refine ⟨K, hK, ?_⟩
  intro M A σ₁ a hA hAM hMcM hσσ ha haA g p j s L hj hs hstable hr hrL Y hY hlin hLh E hE hprev
  have hb := hprod M A σ₁ a hA hAM hMcM hσσ ha haA g p j s L hj hs hstable hr hrL
    (List.replicate (p - s) 0) (by simp) Y hY hlin hLh E hE hprev
  rw [profile_replicate_zero P (g - j) (p - s) (by omega) hstable Y hY, formalProfile_zero_tuple] at hb
  have hunit (c : ℝ) : complexityShift c (1 : Series) = 1 := by
    unfold complexityShift
    simpa only [map_one] using PowerSeries.subst_C (a := shiftVariable c) (1 : ℝ)
  simpa only [hunit, mul_one, List.sum_replicate, nsmul_zero, Nat.cast_zero, mul_zero, Real.exp_zero] using hb

#print axioms actual_scalar_ratio_single_weight
end WP.HigherOrder.V5
