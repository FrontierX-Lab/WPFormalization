import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedLaplaceLeading
import Papers.WP.Proof.Analysis.Painleve.CCH.StableFamilyRealTail

/-! The signed real-axis amplitude of the same two actual canonical functions.
The multiplier is the existing lower-bank-minus-upper-bank expression. -/
noncomputable section
namespace WP.Analysis.PainleveActualTwoSector
open Set Filter Complex
open WP.External.PainleveAnalytic
open PainleveBorel PainleveOrderedJumpActual PainleveCCHActual
open scoped Topology BoundedContinuousFunction

lemma actual_upper_lower_real_laplace :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t →
      actualNativeSolution .upper (t : ℂ) - actualNativeSolution .lower (t : ℂ) =
        orderedLaplaceJump (Real.pi / 4) t := by
  obtain ⟨R, hR, hu⟩ := actualNativeSolution_original_ray .upper (Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨T, _, hl⟩ := actualNativeSolution_original_ray .lower (Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨max R T, lt_max_of_lt_left hR, ?_⟩
  intro t ht
  rw [hu t ((le_max_left _ _).trans ht), hl t ((le_max_right _ _).trans ht)]
  simp only [orderedLaplaceJump, sideSign, neg_one_mul, one_mul, neg_neg]

/-- No numerical evaluation of the actual local coefficient is involved. -/
theorem actual_upper_lower_real_amplitude :
    Tendsto (fun t : ℝ => sqrt (t : ℂ) * exp (t : ℂ) *
      (actualNativeSolution .upper (t : ℂ) - actualNativeSolution .lower (t : ℂ)))
      atTop (𝓝 nativeStokesMultiplier) := by
  obtain ⟨C, R, _, hR, hb⟩ := actual_ordered_rescaled_leading (Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨T, _, heq⟩ := actual_upper_lower_real_laplace
  have hlim : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (max R T)] with t ht
  have htR := (le_max_left R T).trans ht
  have htT := (le_max_right R T).trans ht
  rw [heq t htT]
  have hs : sqrt (t : ℂ) = (Real.rpow t (1 / 2) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast (hR.trans_le htR).le),
      Complex.ofReal_re, Real.sqrt_eq_rpow]
    simp only [Real.rpow_eq_pow]
  rw [hs]
  exact hb t htR

end WP.Analysis.PainleveActualTwoSector
