import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Tight.SeparatingScale
import Papers.WP.Proof.Volumes.FixedGenusCriticalPositivity

/-! Closed unmarked normalized amplitudes: interior positivity follows from the
literal Phi series; the endpoint is the genuine degree-two pure intersection.
The new shared classical input is only the separately recorded finite closed
kappa pairing, not a finite-genus comparison or an asymptotic statement. -/

noncomputable section
namespace WP.V5.Stage1.ShortMarkedGamma
open Set

lemma unmarked_shifted_pos (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) : 0 < shifted P g [] Y := by
  have hs : Stable g 0 := by unfold Stable; omega
  have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY,
      XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  have he : shifted P g [] Y = markedF P g 0 (XR Y) := by
    simpa only [List.replicate_zero] using string_flow_proof P g 0 hs Y hY
  rw [he]
  exact ShortTight.unmarked_cusp_positive P g hg (XR Y) hx

lemma unmarked_normalized_pos (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) : 0 < normalized P g [] Y := by
  have hs : Stable g 0 := by unfold Stable; omega
  by_cases he : Y = y₀
  · subst Y
    have hψ := FixedGenus.critical_psi_pos P g 0 hs
    simp only [List.replicate_zero, List.nil_append] at hψ
    simpa [normalized, hs, deficit, pure] using
      div_pos (mul_pos (show 0 < (3 : ℝ) ^ (dimension g 0) by positivity) hψ)
        (show 0 < ((dimension g 0).factorial : ℝ) by positivity)
  · have hi : Y ∈ Ico (0 : ℝ) y₀ := ⟨hY.1, lt_of_le_of_ne hY.2 he⟩
    rw [normalized, ite_eq_right he]
    exact mul_pos (mul_pos (pow_pos (a_pos Y hi) _) (pow_pos (r_pos Y hi) _))
      (unmarked_shifted_pos P g hg Y hi)

end WP.V5.Stage1.ShortMarkedGamma
