import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepth
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthCoefficients

/-! The Q.3 numerical ancestry bound tends to zero at the source cutoff.

Checkpoint reconstruction. The public declaration type was compared with
the original Lean artifact. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP WP.V5.DenseGeometry Set Filter
open scoped Topology BigOperators

private theorem qAncestryCoefficientSum_nonneg (P : PsiTheory) (g n s : ℕ) :
    0 ≤ qAncestryCoefficientSum P g n s := by
  unfold qAncestryCoefficientSum
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro c _
  dsimp only
  split
  · have hmark (h p d : ℕ) (hp : 1 ≤ p) :
        0 ≤ realCoeff (iteratedDeriv p (Phi P h)) d :=
      (EvaluationBridge.marked_coefficients P h p hp d).1
    refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) ?_) (div_nonneg ?_ ?_)
    · exact Finset.prod_nonneg fun i _ => hmark 0 2 _ (by omega)
    · exact hmark 0 1 _ le_rfl
    · exact hmark g 1 _ le_rfl
    · exact hmark g 1 _ le_rfl
  · exact le_rfl

/-- Along the cusp-dominated regime, the Q.3 logarithmic-depth factor
squeezes the numerical ancestry bound to zero. -/
theorem qAncestryNumericalBound_tendsto_zero (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hdense : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    Tendsto (fun i => qAncestryNumericalBound P (gs i) (ns i)
      (qPruningDepthCutoff (ns i) C₀ - 1) (qPruningLength (ns i))) atTop (𝓝 0) := by
  obtain ⟨A, D, B, C, _, _, hB, hC, hbound⟩ := qAncestryNumericalBound_le P
  obtain ⟨N, hN⟩ := exists_nat_gt A
  have hnat : Tendsto (fun i => (ns i : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hn)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hupper := (qPruningDepth_majorant_tendsto_zero B C C₀ hB.le hC.le hC₀).comp hn
  apply squeeze_zero' _ _ hupper
  · have hP : 0 < physicalP := by unfold physicalP; positivity
    exact Eventually.of_forall fun i => by
      unfold qAncestryNumericalBound
      exact mul_nonneg (by positivity) (qAncestryCoefficientSum_nonneg P _ _ _)
  · filter_upwards [hg.eventually_ge_atTop (N + 2), hn.eventually_ge_atTop (N + 2),
      hdense.eventually_ge_atTop D, hlog.eventually_ge_atTop 1] with i hgi hni hden hL
    have hg2 : 2 ≤ gs i := by omega
    have hg0 : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
    have hgn : D * (gs i : ℝ) ≤ (ns i : ℝ) := (le_div_iff₀ hg0).mp hden
    have hgR : (N : ℝ) + 2 ≤ (gs i : ℝ) := by exact_mod_cast hgi
    have hnR : (N : ℝ) ≤ ((ns i - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ ns i - 1 by omega)
    have hsize : A ≤ min (2 * (gs i : ℝ) - 1) ((ns i - 1 : ℕ) : ℝ) :=
      le_min (by linarith) (hN.le.trans hnR)
    have hL0 : 0 < Real.log ((ns i : ℝ) + 2) := lt_of_lt_of_le zero_lt_one hL
    have hδ : qPruningLength (ns i) ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hL0.le, inv_le_one_of_one_le₀ hL⟩
    have hcut : 0 < qPruningDepthCutoff (ns i) C₀ := Nat.ceil_pos.mpr (mul_pos hC₀ hL0)
    have h := hbound (gs i) (ns i) hg2 hgn hsize
      (qPruningDepthCutoff (ns i) C₀ - 1) _ hδ
    rw [Nat.sub_add_cancel hcut] at h
    exact h

end WP.V5.EndpointCuts
