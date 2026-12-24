import Papers.WP.Proof.Probability.PoissonSignedApproximation
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Ordinary domination of a real point-measure integral by a finite-window count.
This analytical helper is later supplied with the actual Poisson count moment theorem. -/
theorem integral_memLp_of_count_memLp (Q : ProbabilityMeasure (PointMeasure E))
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (W : RelCompactBorelWindow E) (hs : Function.support f ⊆ W.carrier)
    {p : ℝ≥0∞} (hcount : MemLp (fun ξ : PointMeasure E => (ξ.count E W : ℝ)) p Q) :
    MemLp (fun ξ : PointMeasure E => ∫ x, f x ∂ξ.toMeasure) p Q := by
  apply (hcount.const_mul C).mono' (pointMeasure_integral_measurable hf).aestronglyMeasurable
  exact Eventually.of_forall (pointMeasure_integral_norm_le_count hb W hs)

/-- Dominated convergence of genuine random integrals; no simple-function law is postulated. -/
theorem signedSimpleApprox_expectation_tendsto
    (Q : ProbabilityMeasure (PointMeasure E))
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C)
    (W : RelCompactBorelWindow E) (hs : Function.support f ⊆ W.carrier)
    (hcount : Integrable (fun ξ : PointMeasure E => (ξ.count E W : ℝ)) Q) :
    Tendsto (fun n => ∫ ξ : PointMeasure E, (∫ x, signedSimpleApprox f n x ∂ξ.toMeasure) ∂Q)
      atTop (𝓝 (∫ ξ : PointMeasure E, (∫ x, f x ∂ξ.toMeasure) ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun ξ : PointMeasure E => C * ξ.count E W)
  · intro n
    exact (pointMeasure_integral_measurable (signedSimpleApprox f n).measurable).aestronglyMeasurable
  · exact hcount.const_mul C
  · intro n
    exact Eventually.of_forall (pointMeasure_integral_norm_le_count
      (signedSimpleApprox_bound hf hC hb n) W ((signedSimpleApprox_support hf n).trans hs))
  · apply Eventually.of_forall
    intro ξ
    exact signedSimpleApprox_integral_tendsto ξ.toMeasure hf hC hb W.compactClosure
      (hs.trans subset_closure)

/-- The same finite Poisson-window square controls the second moments of all approximants. -/
theorem signedSimpleApprox_square_expectation_tendsto
    (Q : ProbabilityMeasure (PointMeasure E))
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C)
    (W : RelCompactBorelWindow E) (hs : Function.support f ⊆ W.carrier)
    (hcount2 : Integrable (fun ξ : PointMeasure E => (ξ.count E W : ℝ)^2) Q) :
    Tendsto (fun n => ∫ ξ : PointMeasure E, (∫ x, signedSimpleApprox f n x ∂ξ.toMeasure)^2 ∂Q)
      atTop (𝓝 (∫ ξ : PointMeasure E, (∫ x, f x ∂ξ.toMeasure)^2 ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun ξ : PointMeasure E => C^2 * (ξ.count E W : ℝ)^2)
  · intro n
    exact ((pointMeasure_integral_measurable (signedSimpleApprox f n).measurable).pow_const 2).aestronglyMeasurable
  · exact hcount2.const_mul (C^2)
  · intro n
    apply Eventually.of_forall
    intro ξ
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (pointMeasure_integral_norm_le_count
      (signedSimpleApprox_bound hf hC hb n) W ((signedSimpleApprox_support hf n).trans hs) ξ) 2
  · apply Eventually.of_forall
    intro ξ
    exact (signedSimpleApprox_integral_tendsto ξ.toMeasure hf hC hb W.compactClosure
      (hs.trans subset_closure)).pow 2
end WP.Probability.PoissonIntegral
