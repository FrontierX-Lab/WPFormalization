import Papers.WP.Proof.Analysis.ComplexPicard.ComplexPicardDrift
import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorBounds

noncomputable section
namespace WP.Analysis.PainleveMirror
open scoped NNReal

/-- The actual Picard sum for the scaled polynomial mirror system. -/
def scaledSolution (s : ℝ) (z₀ : ℂ) (w₀ : MirrorState) : ℂ → MirrorState :=
  ComplexPicard.solution (scaledField s z₀) (scaledField_differentiable s z₀) 0 w₀

/-- Uniform local existence for the actual scaled mirror system, together with
the affine drift and strict boundary separation needed for continuation past poles.
All vector-field estimates are proved for the concrete polynomial. -/
theorem exists_uniform_scaled_solution (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z₀ : ℂ, ‖z₀‖ ≤ B →
      ∀ w₀ : MirrorState, ‖w₀.1‖ ≤ 1 → ‖w₀.2‖ ≤ C →
        scaledSolution s z₀ w₀ 0 = w₀ ∧
        AnalyticOnNhd ℂ (scaledSolution s z₀ w₀) (Metric.ball 0 4) ∧
        (∀ Z ∈ Metric.closedBall 0 4, scaledSolution s z₀ w₀ Z ∈ Metric.closedBall w₀ 9) ∧
        (∀ Z ∈ Metric.ball 0 4, HasDerivAt (scaledSolution s z₀ w₀)
          (scaledField s z₀ (Z, scaledSolution s z₀ w₀ Z)) Z) ∧
        (∀ Z ∈ Metric.ball 0 4,
          ‖(scaledSolution s z₀ w₀ Z).1 - w₀.1 - Z‖ ≤ ‖Z‖ / 6) ∧
        ∀ Z : ℂ, ‖Z‖ = 3 → 1 < ‖(scaledSolution s z₀ w₀ Z).1‖ := by
  obtain ⟨s₀, hs₀, hest⟩ := exists_uniform_scaledField_bounds B C hB hC
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hsmall z₀ hz₀ w₀ hT hQ
  have hb : ∀ Z ∈ Metric.closedBall (0 : ℂ) 4,
      ∀ w ∈ Metric.closedBall w₀ 9, ‖scaledField s z₀ (Z,w)‖ ≤ 2 :=
    fun Z hZ => (hest s hs hsmall z₀ hz₀ Z hZ w₀ hT hQ).1
  have hL : ∀ Z ∈ Metric.closedBall (0 : ℂ) 4,
      LipschitzOnWith (1 / 8 : ℝ≥0) (fun w => scaledField s z₀ (Z,w)) (Metric.closedBall w₀ 9) :=
    fun Z hZ => (hest s hs hsmall z₀ hz₀ Z hZ w₀ hT hQ).2.1
  have h₀ : scaledSolution s z₀ w₀ 0 = w₀ := ComplexPicard.solution_initial _ _ _ _
  have ha : AnalyticOnNhd ℂ (scaledSolution s z₀ w₀) (Metric.ball 0 4) :=
    ComplexPicard.solution_analytic _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb hL
  have hm : ∀ Z ∈ Metric.closedBall (0 : ℂ) 4,
      scaledSolution s z₀ w₀ Z ∈ Metric.closedBall w₀ 9 :=
    fun Z hZ => ComplexPicard.solution_mem_closedBall _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb hL hZ
  have hd : ∀ Z ∈ Metric.ball (0 : ℂ) 4, HasDerivAt (scaledSolution s z₀ w₀)
      (scaledField s z₀ (Z, scaledSolution s z₀ w₀ Z)) Z :=
    fun Z hZ => ComplexPicard.solution_hasDerivAt _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb hL hZ
  have hnear : ∀ Z ∈ Metric.ball (0 : ℂ) 4,
      ‖(scaledField s z₀ (Z, scaledSolution s z₀ w₀ Z)).1 - 1‖ ≤ 1 / 6 := by
    intro Z hZ
    exact (hest s hs hsmall z₀ hz₀ Z (Metric.ball_subset_closedBall hZ) w₀ hT hQ).2.2
      _ (hm Z (Metric.ball_subset_closedBall hZ))
  have hDrift : ∀ Z ∈ Metric.ball (0 : ℂ) 4,
      ‖(scaledSolution s z₀ w₀ Z).1 - w₀.1 - Z‖ ≤ ‖Z‖ / 6 := by
    intro Z hZ
    have h := ComplexPicard.affine_drift_bound (convex_ball (0 : ℂ) 4)
      (fun Z hZ => (hd Z hZ).fst) hnear (Metric.mem_ball_self (by norm_num)) hZ
    simpa [h₀, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  refine ⟨h₀, ha, hm, hd, hDrift, ?_⟩
  intro Z hZ
  have hZball : Z ∈ Metric.ball (0 : ℂ) 4 := by simpa [Metric.mem_ball, hZ] using (show (3 : ℝ) < 4 by norm_num)
  have hD := hDrift Z hZball
  have h₁ := norm_sub_le (scaledSolution s z₀ w₀ Z).1 w₀.1
  have h₂ := norm_sub_le ((scaledSolution s z₀ w₀ Z).1 - w₀.1)
    ((scaledSolution s z₀ w₀ Z).1 - w₀.1 - Z)
  rw [show (scaledSolution s z₀ w₀ Z).1 - w₀.1 -
    ((scaledSolution s z₀ w₀ Z).1 - w₀.1 - Z) = Z by ring] at h₂
  rw [hZ] at hD h₂
  linarith

end WP.Analysis.PainleveMirror
