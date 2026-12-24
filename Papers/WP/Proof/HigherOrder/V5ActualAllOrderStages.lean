import Papers.WP.Proof.HigherOrder.V5GlobalHighGenusRow
import Papers.WP.Proof.HigherOrder.V5GlobalProfileExponentialRow
import Papers.WP.Proof.HigherOrder.V5GlobalOneGenusRow
import Papers.WP.Proof.HigherOrder.RecursiveRemainderProof

/-! Four source-correct actual stages close by positive simultaneous strong
induction. No finiteness of an unknown supremum is assumed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

theorem actual_all_order_exponential_stages (P : PsiTheory)
    (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ < σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ C Q M : ℝ, 0 < C ∧ 0 < Q ∧ 2 ≤ M ∧ 2 * A ≤ M ∧
      ∀ L : ℕ, 1 ≤ L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st L (C * Q ^ L) := by
  obtain ⟨Dp, Bp, Mp, hDp, hBp1, hMp, hprow⟩ := global_profile_exponential_stage P σ₀ σ₁ A hσ₀ hσσ hA hgap
  have hBp : 0 < Bp := by linarith
  obtain ⟨Dc, Bc, Mc, hDc, hBc2, hMc, hcrow⟩ := global_cusp_exponential_stage P σ₀ σ₁ A hσ₀ hσσ.le hA hgap
  obtain ⟨Dh, Bh, Mh, hDh, hBh2, hMh, hhrow⟩ := global_high_genus_exponential_stage P σ₀ σ₁ A hσ₀ hσσ.le hA hgap
  obtain ⟨Dg, Bg, Mg, hDg, hBg2, hMg, hgrow⟩ := global_one_genus_exponential_stage P σ₀ σ₁ A hσ₀ hσσ.le hA hgap
  have hBc : 0 < Bc := by linarith
  have hBh : 0 < Bh := by linarith
  have hBg : 0 < Bg := by linarith
  have hσ₁ : 0 < σ₁ := hσ₀.trans hσσ
  obtain ⟨C₁, hC₁, hfirst⟩ := actual_first_order_exponential_stages P σ₁ hσ₁
  let M : ℝ := max (2 * A) (Mp + Mc + Mh + Mg)
  have hpM : Mp ≤ M := (show Mp ≤ Mp + Mc + Mh + Mg by linarith).trans (le_max_right _ _)
  have hcM : Mc ≤ M := (show Mc ≤ Mp + Mc + Mh + Mg by linarith).trans (le_max_right _ _)
  have hhM : Mh ≤ M := (show Mh ≤ Mp + Mc + Mh + Mg by linarith).trans (le_max_right _ _)
  have hgM : Mg ≤ M := (show Mg ≤ Mp + Mc + Mh + Mg by linarith).trans (le_max_right _ _)
  have hM2 : 2 ≤ M := hMp.trans hpM
  have hMA : 2 * A ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  let D : ℝ := Dp + Dc + Dh + Dg + 1
  let B : ℝ := Bp + Bc + Bh + Bg + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hpD : Dp ≤ D := by dsimp [D]; linarith
  have hcD : Dc ≤ D := by dsimp [D]; linarith
  have hhD : Dh ≤ D := by dsimp [D]; linarith
  have hgD : Dg ≤ D := by dsimp [D]; linarith
  have hpB : Bp ≤ B := by dsimp [B]; linarith
  have hcB : Bc ≤ B := by dsimp [B]; linarith
  have hhB : Bh ≤ B := by dsimp [B]; linarith
  have hgB : Bg ≤ B := by dsimp [B]; linarith
  let U : Fin 4 → ℕ → ℝ → Prop := ExponentialRemainderStage P M A σ₁
  have hmono : ∀ s n, Monotone (U s n) := exponentialRemainderStage_mono P M A σ₁ hM0
  have hbase : ∀ s, U s 1 C₁ := hfirst M A hA hMA
  have hP : ∀ n : ℕ, 2 ≤ n → ∀ e : ℕ → ℝ, (∀ m, 0 ≤ e m) →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ s, U s m (e m)) →
      U 0 n (D * B ^ n + ∑ i ∈ Finset.Icc 1 n, D * B ^ i * e (n - i)) := by
    intro n hn e he hprev
    have hp := hprow M hpM n hn e he hprev
    apply hmono 0 n _ hp
    simpa only [zero_add, mul_zero, add_zero] using
      scalar_row_budget_mono Dp Bp D B 0 hDp.le hBp.le hD.le hpD hpB (by norm_num) n e he
  have hC : ∀ n : ℕ, 2 ≤ n → ∀ E : ℝ, 0 ≤ E → U 0 n E →
      U 1 n (D * B ^ n + D * E) := by
    intro n hn E hE hU
    have hc := hcrow M hcM n (by omega) E hE hU
    apply hmono 1 n _ hc
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using
      scalar_row_budget_mono Dc Bc D B E hDc.le hBc.le hD.le hcD hcB hE n (fun _ => 0) (fun _ => le_rfl)
  have hH : ∀ n : ℕ, 2 ≤ n → ∀ e : ℕ → ℝ, (∀ m, 0 ≤ e m) →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ s, U s m (e m)) →
      ∀ E : ℝ, 0 ≤ E → U 0 n E →
      U 2 n (D * B ^ n + D * E + ∑ i ∈ Finset.Icc 1 n, D * B ^ i * e (n - i)) := by
    intro n hn e he hprev E hE hU
    have hh := hhrow M hhM n (by omega) e he hprev E hE hU
    exact hmono 2 n (scalar_row_budget_mono Dh Bh D B E hDh.le hBh.le hD.le hhD hhB hE n e he) hh
  have hG : ∀ n : ℕ, 2 ≤ n → ∀ e : ℕ → ℝ, (∀ m, 0 ≤ e m) →
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ s, U s m (e m)) →
      ∀ C H : ℝ, 0 ≤ C → 0 ≤ H → U 1 n C → U 2 n H →
      U 3 n (D * B ^ n + D * (H + C) + ∑ i ∈ Finset.Icc 1 n, D * B ^ i * e (n - i)) := by
    intro n hn e he hprev C H hC hH hUc hUh
    have hg := hgrow M hgM n (by omega) e he hprev C H hC hH hUc hUh
    exact hmono 3 n (scalar_row_budget_mono Dg Bg D B (H + C) hDg.le hBg.le hD.le hgD hgB
      (add_nonneg hH hC) n e he) hg
  obtain ⟨C, Q, hC, hQ, hbound⟩ := four_stage_predicate_geometric_closure U D D B D C₁
    hD.le hD.le hB hD.le hC₁.le hmono hbase hP hC hH hG
  exact ⟨C, Q, M, hC, hQ, hM2, hMA, hbound⟩

#print axioms actual_all_order_exponential_stages
end WP.HigherOrder.V5
