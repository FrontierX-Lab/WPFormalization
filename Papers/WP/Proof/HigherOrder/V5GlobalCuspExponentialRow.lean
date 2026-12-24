import Papers.WP.Proof.HigherOrder.V5SelectedLargeWeightRow
import Papers.WP.Proof.HigherOrder.V5ActualCuspExponentialRow

/-! The actual cusp stage includes every stable state and every scale.
The only current-order error premise is the already available profile stage. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma global_cusp_exponential_stage
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ D B M₀ : ℝ, 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ L : ℕ, 1 ≤ L → ∀ E : ℝ, 0 ≤ E →
      ExponentialRemainderStage P M A σ₁ 0 L E →
      ExponentialRemainderStage P M A σ₁ 1 L (D * (E + B ^ L)) := by
  obtain ⟨Ds, Bs, Ms, hDs, hBs, hMs, hsmall⟩ := actual_cusp_small_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  obtain ⟨Dl, Bl, Ml, hDl, hBl, hMl, hlarge⟩ := selected_actual_large_weight_exponential P σ₀ σ₁ A (1 / 2) hσ₀ hσσ hA (by linarith) (by norm_num)
  let D := Ds + Dl
  let B := max Bs Bl
  refine ⟨D, B, max Ms Ml, by dsimp [D]; positivity, hBs.trans (le_max_left _ _), hMs.trans (le_max_left _ _), ?_⟩
  intro M hM L hL E hE hprofile
  have hMsM : Ms ≤ M := (le_max_left _ _).trans hM
  have hMlM : Ml ≤ M := (le_max_right _ _).trans hM
  change ExponentialProfileRemainderBound P M A σ₁ L E at hprofile
  change ExponentialScalarRemainderBound (cuspCorrection P) (formalCusp P) (fun _ => True) M A L (D * (E + B ^ L))
  intro a ha haA g p _hp' hp hs hh Y hY
  have hM0 : 0 ≤ M := by linarith [hMs.trans hMsM]
  have hZ0 := exponentialOrderScale_nonneg hM0 ha p L
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  by_cases hsmall' : exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 / 2
  · have hb := hsmall M hMsM L hL E hE hprofile a ha haA g p hp hs hh hsmall' Y hY
    apply hb.trans
    have ht := mul_le_mul (show Ds ≤ D by dsimp [D]; linarith)
      (add_le_add le_rfl (pow_le_pow_left₀ (by linarith) (le_max_left Bs Bl) L)) (by positivity : 0 ≤ E + Bs ^ L) hD0
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (pow_nonneg hZ0 L)) (by positivity)
  · have hb := (hlarge M hMlM a ha haA L hL).2 g p hp hs hh (le_of_not_gt hsmall') Y hY
    have hc := (le_add_of_nonneg_right (abs_nonneg _)).trans hb
    apply hc.trans
    have ht := mul_le_mul (show Dl ≤ D by dsimp [D]; linarith)
      (pow_le_pow_left₀ hBl.le (le_max_right Bs Bl) L) (pow_nonneg hBl.le L) hD0
    have ht' : Dl * Bl ^ L ≤ D * (E + B ^ L) := ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE) hD0)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (pow_nonneg hZ0 L)) (by positivity)

#print axioms global_cusp_exponential_stage
end WP.HigherOrder.V5
