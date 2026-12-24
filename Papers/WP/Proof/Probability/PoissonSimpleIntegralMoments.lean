import Papers.WP.Proof.Probability.PoissonWindowMoments

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]

/-- Exact finite decomposition of the original signed simple-function integral into counts. -/
theorem pointMeasure_simple_integral_eq_sum (f : SimpleFunc E ℝ)
    (K : Set E) (hK : IsCompact K) (hs : Function.support (f : E → ℝ) ⊆ K)
    (ξ : PointMeasure E) :
    (∫ x, f x ∂ξ.toMeasure) = ∑ v : f.range,
      v.val * (ξ.count E (simpleFuncLevelWindow f K hK v) : ℝ) := by
  have h := simpleFunc_comp_integral_levelWindow ξ.toMeasure f K hK hs id rfl
  simpa only [id_eq, PointMeasure.count_spec, ENNReal.toReal_natCast, mul_comm] using h

/-- Every finite moment for a genuine signed compactly supported simple Poisson integral. -/
theorem poisson_simple_integral_memLp (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hs : Function.support (f : E → ℝ) ⊆ K) (n : ℕ) :
    MemLp (fun ξ : PointMeasure E => ∫ x, f x ∂ξ.toMeasure) n Q := by
  simp_rw [pointMeasure_simple_integral_eq_sum f K hK hs]
  exact poisson_linearWindow_memLp μ Q hQ (simpleFuncLevelWindow f K hK) (fun v => v.val) n

/-- Campbell's formula for signed simple functions, derived from actual count laws. -/
theorem poisson_simple_integral_mean (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hs : Function.support (f : E → ℝ) ⊆ K) :
    (∫ ξ : PointMeasure E, (∫ x, f x ∂ξ.toMeasure) ∂Q) = ∫ x, f x ∂μ := by
  simp_rw [pointMeasure_simple_integral_eq_sum f K hK hs]
  rw [poisson_linearWindow_mean μ Q hQ]
  simpa only [id_eq, mul_comm] using
    (simpleFunc_comp_integral_levelWindow μ f K hK hs id rfl).symm

/-- The Poisson variance formula for signed simple functions, including the zero level. -/
theorem poisson_simple_integral_variance (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hs : Function.support (f : E → ℝ) ⊆ K) :
    variance (fun ξ : PointMeasure E => ∫ x, f x ∂ξ.toMeasure) Q = ∫ x, (f x)^2 ∂μ := by
  simp_rw [pointMeasure_simple_integral_eq_sum f K hK hs]
  rw [poisson_linearWindow_variance μ Q hQ _ (simpleFuncLevelWindow_disjoint f K hK)]
  simpa only [mul_comm] using
    (simpleFunc_comp_integral_levelWindow μ f K hK hs (fun t => t^2) (by norm_num)).symm

/-- The actual second moment, suitable for dominated-convergence passage. -/
theorem poisson_simple_integral_second (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (f : SimpleFunc E ℝ) (K : Set E) (hK : IsCompact K)
    (hs : Function.support (f : E → ℝ) ⊆ K) :
    (∫ ξ : PointMeasure E, (∫ x, f x ∂ξ.toMeasure)^2 ∂Q) =
      (∫ x, (f x)^2 ∂μ) + (∫ x, f x ∂μ)^2 := by
  have h := variance_eq_sub (poisson_simple_integral_memLp μ Q hQ f K hK hs 2)
  rw [poisson_simple_integral_variance μ Q hQ f K hK hs,
    poisson_simple_integral_mean μ Q hQ f K hK hs] at h
  simp only [Pi.pow_apply] at h
  linarith
end WP.Probability.PoissonIntegral
