import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ActualSuprema

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open Set WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining

lemma actual_exact_factor_control (P : PsiTheory) :
    ∃ δ Cex : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ M : ℕ, 2 ≤ M → ExactFactorControl P M δ Cex := by
  obtain ⟨δ,hδ,hδ1,hinv⟩ := cusp_inverse_small_weight_uniform P
  obtain ⟨X,hX,hscalar⟩ := scalar_corrections_abs_uniform P
  let Cex := 3 + X
  refine ⟨δ,Cex,hδ,hδ1,?_⟩
  intro M hM
  refine ⟨by dsimp [Cex]; linarith,?_,?_⟩
  · intro g d hd hs Y hY
    obtain ⟨hn,hp⟩ := (profile_monotone P g d hs 0 (by omega) Y hY).2
    rw [abs_of_nonneg hn]
    exact hp.trans (by dsimp [Cex]; linarith)
  · intro g p hp hs hh Y hY L hL hsmall
    have hi := hinv (M : ℝ) (complexity g p : ℝ) (by exact_mod_cast hM)
      (by exact_mod_cast (by omega : 0 < complexity g p)) p L hp hL hsmall
      g p hp (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega) Y hY
    have hb := hscalar g p hp hs Y hY
    have hc := (le_add_of_nonneg_right (abs_nonneg _)).trans hb
    have hg := (le_add_of_nonneg_left (abs_nonneg _)).trans hb
    exact ⟨hc.trans (by dsimp [Cex]; linarith),hi.2.trans (by dsimp [Cex]; linarith),
      hg.trans (by dsimp [Cex]; linarith)⟩

lemma exact_factor_control_smaller (P : PsiTheory) (M : ℕ) (δ δ' Cex : ℝ) (hδ : δ ≤ δ')
    (h : ExactFactorControl P M δ' Cex) : ExactFactorControl P M δ Cex := by
  refine ⟨h.1,h.2.1,?_⟩
  intro g p hp hs hh Y hY L hL hsmall
  exact h.2.2 g p hp hs hh Y hY L hL (hsmall.trans_le hδ)

end WP.V5.PolynomialRemainder
