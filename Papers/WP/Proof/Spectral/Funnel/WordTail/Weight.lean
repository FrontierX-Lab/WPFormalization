import Papers.WP.Proof.Spectral.Funnel.Word.FunnelWordBound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelWordTail
open Real Finset WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof

/-- Exact exponential weight of the ACTUAL matrix word, bounded by the source
geometric factor times all individual integer-power weights. No arbitrary
length sequence or class-counting estimate is a premise. -/
theorem actual_word_weight_bound (z s : ℝ) (hz : 0<z) (hs : 0<s)
    (q : ℕ) (hq : 1≤q) (m n : Fin q→ℤ) (hm : ∀i,m i≠0) (hn : ∀i,n i≠0) :
    exp (-z*hyperbolicTranslationLength (alternatingWord s m n)) ≤
      (exp (-z*s))^q * ∏i:Fin q, |(m i:ℝ)|^(-2*z)*|(n i:ℝ)|^(-2*z) := by
  have hword := funnel_word_proved s hs q hq m n hm hn
  calc
    _ ≤ exp (-z*((q:ℝ)*s+2*∑i:Fin q,log |(m i:ℝ)*(n i:ℝ)|)) := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hword (by linarith)
    _ = (exp (-z*s))^q * ∏i:Fin q, |(m i:ℝ)|^(-2*z)*|(n i:ℝ)|^(-2*z) := by
      have hp (i:Fin q) : 0 < |(m i:ℝ)| ∧ 0 < |(n i:ℝ)| :=
        ⟨abs_pos.mpr (by exact_mod_cast hm i),abs_pos.mpr (by exact_mod_cast hn i)⟩
      simp_rw [Real.rpow_def_of_pos (hp _).1,Real.rpow_def_of_pos (hp _).2,
        ←Real.exp_add]
      rw [←Real.exp_sum,←Real.exp_nat_mul,←Real.exp_add]
      congr 1
      simp_rw [abs_mul,Real.log_mul (ne_of_gt (hp _).1) (ne_of_gt (hp _).2)]
      simp_rw [Finset.sum_add_distrib,←Finset.sum_mul]
      ring

end WP.V5.Spectral.FunnelWordTail
