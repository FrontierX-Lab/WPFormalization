import Papers.WP.Proof.Geometry.ProperCostIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Almost-everywhere convergence of the literal capped ambient-ball integrals. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.ProperCosts
open Set Filter MeasureTheory
open scoped Topology NNReal

theorem capped_exp_integral_tendsto_zero (f : ℕ → ℝ≥0 → ℝ)
    (hf : ∀ n, Measurable (f n)) (hnonneg : ∀ n r, 0 ≤ f n r)
    (hlim : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => f n r.toNNReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r : ℝ in Ioi 0,
      Real.exp (-r) * min 1 (f n r.toNNReal)) atTop (𝓝 0) := by
  have he : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 0) volume := by
    simpa only [neg_mul, one_mul] using
      exp_neg_integrableOn_Ioi (0 : ℝ) (b := 1) zero_lt_one
  have ht := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun _ => (0 : ℝ))
    (fun r : ℝ => Real.exp (-r))
    (fun n => (capped_exp_integrable (f n) (hf n) (hnonneg n)).aestronglyMeasurable)
    he
    (fun n => ae_of_all _ (fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (le_min zero_le_one (hnonneg n r.toNNReal)))]
      calc
        Real.exp (-r) * min 1 (f n r.toNNReal) ≤ Real.exp (-r) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
        _ = Real.exp (-r) := mul_one _))
    (hlim.mono (fun r hr => by
      have hi : Tendsto (fun n => min (1 : ℝ) (f n r.toNNReal)) atTop
          (𝓝 (min (1 : ℝ) 0)) := tendsto_const_nhds.min hr
      have hm : Tendsto (fun n => Real.exp (-r) * min 1 (f n r.toNNReal)) atTop
          (𝓝 (Real.exp (-r) * min (1 : ℝ) 0)) := tendsto_const_nhds.mul hi
      simpa only [min_eq_right zero_le_one, mul_zero] using hm))
  simpa only [integral_zero] using ht

theorem ball_ghp_integral_tendsto_zero (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured)
    (hballs : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => compactGHP
        (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace X.toPointedMeasured r.toNNReal)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1
      (compactGHP (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace X.toPointedMeasured r.toNNReal))) atTop (𝓝 0) := by
  apply capped_exp_integral_tendsto_zero
    (fun n r => compactGHP (closedBallSpace (Xn n).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r))
    (fun n => ball_ghp_measurable (Xn n) X) _ hballs
  intro n r
  exact (Classical.compact_finite_rooted_ghp ((Xn n).closedBall r) (X.closedBall r)
    (X.closedBall r)).1

theorem ball_gp_integral_tendsto_zero (Xn : ℕ → ProperPointedMeasured)
    (X : ProperPointedMeasured)
    (hballs : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => compactGP
        (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace X.toPointedMeasured r.toNNReal)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1
      (compactGP (closedBallSpace (Xn n).toPointedMeasured r.toNNReal)
        (closedBallSpace X.toPointedMeasured r.toNNReal))) atTop (𝓝 0) := by
  apply capped_exp_integral_tendsto_zero
    (fun n r => compactGP (closedBallSpace (Xn n).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r))
    (fun n => ball_gp_measurable (Xn n) X) _ hballs
  intro n r
  exact (Classical.compact_finite_rooted_gp ((Xn n).closedBall r) (X.closedBall r)
    (X.closedBall r)).1

end WP.V5.MeasuredGeometry.ProperCosts
