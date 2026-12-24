import Papers.WP.Proof.HigherOrder.V5GlobalCuspExponentialRow
import Papers.WP.Proof.HigherOrder.V5ActualHighGenusRow
import Papers.WP.Proof.HigherOrder.GlobalScalarRemainderRows

/-! Global current-profile to p>=2 genus stage, at the exact exponential
scale and for all stable states. Strict lower orders supply every ratio error. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma global_high_genus_exponential_stage
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ, 2 ≤ L → ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4, ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ H : ℝ, 0 ≤ H → ExponentialRemainderStage P M A σ₁ 0 L H →
      ExponentialRemainderStage P M A σ₁ 2 L
        (D * (H + (∑ k ∈ Finset.Icc 1 L, B ^ k * E (L - k)) + B ^ L)) := by
  obtain ⟨Ds, Bs, Ms, δ, hDs, hBs, hMs, hδ, _hδ2, hsmall⟩ := actual_high_genus_small_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  obtain ⟨Dl, Bl, Ml, hDl, hBl, hMl, hlarge⟩ := selected_actual_large_weight_exponential P σ₀ σ₁ A δ hσ₀ hσσ hA (by linarith) hδ
  let D := Ds + Dl
  let B := max Bs Bl
  refine ⟨D, B, max Ms Ml, by dsimp [D]; positivity, hBs.trans (le_max_left _ _), hMs.trans (le_max_left _ _), ?_⟩
  intro M hM L hL E hE hprev H hH hprofile
  have hMsM : Ms ≤ M := (le_max_left _ _).trans hM
  have hMlM : Ml ≤ M := (le_max_right _ _).trans hM
  change ExponentialProfileRemainderBound P M A σ₁ L H at hprofile
  change ExponentialScalarRemainderBound (genusCorrection P) (formalGenus P) (fun p => 2 ≤ p) M A L _
  intro a ha haA g p hp2 hp hs hh Y hY
  have hM0 : 0 ≤ M := by linarith [hMs.trans hMsM]
  have hZ0 := exponentialOrderScale_nonneg hM0 ha p L
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  let V := ∑ k ∈ Finset.Icc 1 L, B ^ k * E (L - k)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun k hk => mul_nonneg (by dsimp [B]; positivity) (hE _))
  by_cases hsmall' : exponentialOrderScale M a p L / (complexity g p : ℝ) < δ
  · have hb := hsmall M hMsM L hL E hE hprev H hH hprofile a ha haA g p hp2 hs hh hsmall' Y hY
    have hconv : (∑ k ∈ Finset.range L, if 1 ≤ k then Bs ^ k * E (L - k) else 0) ≤ V := by
      apply (strict_geometric_loss_sum_le_Icc Bs (by linarith) L E hE).trans
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_left Bs Bl) k) (hE _)
    apply hb.trans
    have ht := mul_le_mul (show Ds ≤ D by dsimp [D]; linarith)
      (add_le_add (add_le_add le_rfl hconv) (pow_le_pow_left₀ (by linarith) (le_max_left Bs Bl) L))
      (by exact add_nonneg (add_nonneg hH (Finset.sum_nonneg (fun k hk => by split_ifs; exact mul_nonneg (by positivity) (hE _); exact le_rfl))) (by positivity)) hD0
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (pow_nonneg hZ0 L)) (by positivity)
  · have hb := (hlarge M hMlM a ha haA L (by omega)).2 g p hp hs hh (le_of_not_gt hsmall') Y hY
    have hc := (le_add_of_nonneg_left (abs_nonneg _)).trans hb
    apply hc.trans
    have ht := mul_le_mul (show Dl ≤ D by dsimp [D]; linarith)
      (pow_le_pow_left₀ hBl.le (le_max_right Bs Bl) L) (pow_nonneg hBl.le L) hD0
    have ht' : Dl * Bl ^ L ≤ D * (H + V + B ^ L) := ht.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_nonneg hH hV)) hD0)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (pow_nonneg hZ0 L)) (by positivity)

#print axioms global_high_genus_exponential_stage
end WP.HigherOrder.V5
