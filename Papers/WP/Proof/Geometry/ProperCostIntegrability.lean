import Papers.WP.Proof.Geometry.ProperCostMeasurability
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Exact unscaled, ambient-ball integral integrability by exp(-r) domination. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.ProperCosts
open Set Filter MeasureTheory
open scoped Topology NNReal

theorem capped_exp_integrable (f : ℝ≥0 → ℝ) (hf : Measurable f)
    (hnonneg : ∀ r, 0 ≤ f r) :
    IntegrableOn (fun r : ℝ => Real.exp (-r) * min 1 (f r.toNNReal)) (Ioi 0) volume := by
  have he : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 0) volume := by
    simpa only [neg_mul, one_mul] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := 1) zero_lt_one
  have hm : Measurable (fun r : ℝ => Real.exp (-r) * min 1 (f r.toNNReal)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.mul
      (measurable_const.min (hf.comp measurable_real_toNNReal))
  apply he.mono_nonneg hm.aestronglyMeasurable
  · exact ae_of_all _ (fun r => mul_nonneg (Real.exp_pos _).le
      (le_min zero_le_one (hnonneg r.toNNReal)))
  · apply ae_of_all
    intro r
    calc Real.exp (-r) * min 1 (f r.toNNReal) ≤ Real.exp (-r) * 1 :=
           mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
         _ = Real.exp (-r) := mul_one _

theorem ball_ghp_integrable (X Y : ProperPointedMeasured) :
    IntegrableOn (fun r : ℝ => Real.exp (-r) * min 1
      (compactGHP (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal))) (Ioi 0) volume := by
  apply capped_exp_integrable _ (ball_ghp_measurable X Y)
  intro r
  exact (Classical.compact_finite_rooted_ghp (X.closedBall r) (Y.closedBall r)
    (X.closedBall r)).1

theorem ball_gp_integrable (X Y : ProperPointedMeasured) :
    IntegrableOn (fun r : ℝ => Real.exp (-r) * min 1
      (compactGP (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal))) (Ioi 0) volume := by
  apply capped_exp_integrable _ (ball_gp_measurable X Y)
  intro r
  exact CompactMeasuredComparison.compactGP_nonneg (X.closedBall r) (Y.closedBall r)

end WP.V5.MeasuredGeometry.ProperCosts
