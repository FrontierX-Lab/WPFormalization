import Papers.WP.Proof.Probability.PoissonSimpleIntegralMoments
import Papers.WP.Proof.External.PoissonIntegralMoments

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Complete actual Poisson integral moments on a finite prefix. All assumptions concern
only the original law, the bounded measurable test, and its genuine support. -/
theorem poisson_integral_moments_prefix
    (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) (hQ : IsPoissonPointProcessLaw ℝ≥0 μ Q)
    (f : ℝ≥0 → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (R : ℝ≥0) (hs : Function.support f ⊆ Iic R) :
    (∀ n : ℕ, MemLp (fun ξ : PointMeasure ℝ≥0 => ∫ x, f x ∂ξ.toMeasure) n Q) ∧
    (∫ ξ : PointMeasure ℝ≥0, (∫ x, f x ∂ξ.toMeasure) ∂Q) = ∫ x, f x ∂μ ∧
    variance (fun ξ : PointMeasure ℝ≥0 => ∫ x, f x ∂ξ.toMeasure) Q = ∫ x, (f x)^2 ∂μ := by
  let W := nnrealPrefixWindow R
  have hK := nnreal_prefix_isCompact R
  have hcount (n : ℕ) := poisson_count_memLp μ Q hQ W n
  have hall (n : ℕ) : MemLp (fun ξ : PointMeasure ℝ≥0 => ∫ x, f x ∂ξ.toMeasure) n Q :=
    integral_memLp_of_count_memLp Q hf hb W hs (hcount n)
  have hmQ := signedSimpleApprox_expectation_tendsto Q hf hC hb W hs
    ((hcount 1).integrable (by simp))
  have hmμ := signedSimpleApprox_integral_tendsto μ hf hC hb hK hs
  have hm (n : ℕ) := poisson_simple_integral_mean μ Q hQ (signedSimpleApprox f n)
    (Iic R) hK ((signedSimpleApprox_support hf n).trans hs)
  simp_rw [hm] at hmQ
  have hmean : (∫ ξ : PointMeasure ℝ≥0, (∫ x, f x ∂ξ.toMeasure) ∂Q) = ∫ x, f x ∂μ :=
    tendsto_nhds_unique hmQ hmμ
  have hsQ := signedSimpleApprox_square_expectation_tendsto Q hf hC hb W hs
    (hcount 2).integrable_sq
  have hsμ := (signedSimpleApprox_sq_integral_tendsto μ hf hC hb hK hs).add (hmμ.pow 2)
  have hsimp (n : ℕ) := poisson_simple_integral_second μ Q hQ (signedSimpleApprox f n)
    (Iic R) hK ((signedSimpleApprox_support hf n).trans hs)
  simp_rw [hsimp] at hsQ
  have hsecond : (∫ ξ : PointMeasure ℝ≥0, (∫ x, f x ∂ξ.toMeasure)^2 ∂Q) =
      (∫ x, (f x)^2 ∂μ) + (∫ x, f x ∂μ)^2 := tendsto_nhds_unique hsQ hsμ
  refine ⟨hall, hmean, ?_⟩
  rw [variance_eq_sub (hall 2)]
  simp only [Pi.pow_apply]
  rw [hsecond, hmean]
  ring

/-- An actual inhabitant of the unchanged stage-one interface. -/
theorem poissonIntegralMoments_proved : WP.External.PoissonIntegralMoments where
  moments := by
    intro μ _ Q hQ f hf hb hs
    obtain ⟨C, hC⟩ := hb
    obtain ⟨R, hR⟩ := hs
    exact poisson_integral_moments_prefix μ Q hQ f hf C
      ((norm_nonneg (f 0)).trans (hC 0)) hC R hR

end WP.Probability.PoissonIntegral
