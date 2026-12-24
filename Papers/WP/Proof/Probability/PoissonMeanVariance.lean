import Papers.WP.Proof.Probability.PoissonSecondMoment
import Papers.WP.Proof.Probability.MarkedPoissonPrefix

/-! Conversion of the previously proved actual nonnegative first moment and
variance of the same original Poisson measure. The first-moment series proof is reused. -/
noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem poisson_natCast_mean (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun n : ℕ => Nat.cast_nonneg n))
    (Measurable.of_discrete.aestronglyMeasurable)]
  simp only [ENNReal.ofReal_natCast]
  rw [WP.Probability.lintegral_natCast_poissonMeasure]
  rfl

theorem poisson_natCast_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) :=
  (poisson_natCast_memLp r 1).integrable (by simp)

theorem poisson_natCast_variance (r : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = (r : ℝ) := by
  rw [variance_eq_sub (poisson_natCast_memLp r 2)]
  change (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r) -
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r)^2 = (r : ℝ)
  rw [poisson_natCast_second, poisson_natCast_mean]
  ring

end WP.Probability.PoissonIntegral
