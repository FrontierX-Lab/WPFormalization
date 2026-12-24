import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraSolution
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelPairForcing

/-! Instantiation of the proved contraction with the same actual Borel kernel,
forcing and primitive. No local expansion is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric

/-- Actual analytic pair, with the actual primitive value at its positive anchor. -/
theorem exists_nativeBorel_analytic_pair :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ∃ A B : ℂ → ℂ,
      ContinuousOn A (closedBall (0 : ℂ) ρ) ∧ ContinuousOn B (closedBall (0 : ℂ) ρ) ∧
      AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ) ∧ AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ) ∧
      A ρ + B ρ = nativeBorelLocalQ ρ ∧
      (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, z * deriv B z - (1 / 2 : ℂ) * B z =
        pairBInput ρ nativeBorelPairKernel (nativeBorelPairForcing ρ) A B z) := by
  obtain ⟨C, hC, hbound⟩ := nativeBorelPairKernel_exists_bound
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let ρ : ℝ := min (1 / 8) (1 / (112 * C))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ8 : ρ ≤ 1 / 8 := min_le_left _ _
  have hρC : ρ ≤ 1 / (112 * C) := min_le_right _ _
  have hsmall : 56 * ρ * C ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 112 * C)).mp hρC
    nlinarith
  have hker : closedBall (0 : ℂ) (2 * ρ) ⊆ closedBall (0 : ℂ) (1 / 2) :=
    closedBall_subset_closedBall (by linarith)
  have hdom : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (1 / 4) :=
    closedBall_subset_ball (by linarith)
  have hforce := nativeBorelPairForcing_analytic hρ (by linarith : ρ ≤ 1 / 2)
  refine ⟨ρ, hρ, by linarith, ?_⟩
  exact exists_analytic_pair_solution hρ (by linarith) hC hsmall
    nativeBorelPairKernel (nativeBorelPairForcing ρ)
    (nativeBorelPairKernel_analytic_closedHalfBall.mono hker)
    (hforce.continuousOn.mono hdom)
    (hforce.mono (ball_subset_closedBall.trans hdom))
    (fun z hz => hbound z (hker hz)) (nativeBorelLocalQ ρ)

end WP.Analysis.PainleveBorel
