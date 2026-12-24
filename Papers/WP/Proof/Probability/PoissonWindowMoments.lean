import Papers.WP.Proof.Probability.PoissonWindowIndependence
import Papers.WP.Proof.Probability.PointIntegralApproximation
import Papers.WP.Proof.Probability.PoissonScalarMoments
import Papers.WP.Proof.Probability.PoissonLaplaceSimple
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- All finite moments of the original count, transferred from its actual Poisson law. -/
theorem poisson_count_memLp (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (W : RelCompactBorelWindow E) (n : ℕ) :
    MemLp (fun ξ : PointMeasure E => (ξ.count E W : ℝ)) n Q :=
  (poisson_pointMeasure_window_count_hasLaw E μ Q hQ W).memLp_fun_comp
    (poisson_natCast_memLp (μ W.carrier).toNNReal n)

theorem poisson_count_mean (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (W : RelCompactBorelWindow E) :
    (∫ ξ : PointMeasure E, (ξ.count E W : ℝ) ∂Q) = (μ W.carrier).toReal := by
  have h := (poisson_pointMeasure_window_count_hasLaw E μ Q hQ W).integral_comp
    (Measurable.of_discrete.aestronglyMeasurable :
      AEStronglyMeasurable (fun n : ℕ => (n : ℝ)) (poissonMeasure (μ W.carrier).toNNReal))
  simpa only [Function.comp_def, poisson_natCast_mean, ENNReal.toReal] using h

theorem poisson_count_variance (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    (W : RelCompactBorelWindow E) :
    variance (fun ξ : PointMeasure E => (ξ.count E W : ℝ)) Q = (μ W.carrier).toReal := by
  have hl := poisson_pointMeasure_window_count_hasLaw E μ Q hQ W
  have h := variance_map (X := fun n : ℕ => (n : ℝ))
    Measurable.of_discrete.aemeasurable hl.aemeasurable
  rw [hl.map_eq] at h
  simpa only [Function.comp_def, poisson_natCast_variance, ENNReal.toReal] using h.symm

theorem poisson_linearWindow_memLp (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    {ι : Type*} [Fintype ι] (B : ι → RelCompactBorelWindow E) (a : ι → ℝ) (n : ℕ) :
    MemLp (fun ξ : PointMeasure E => ∑ i, a i * (ξ.count E (B i) : ℝ)) n Q := by
  simpa only [Finset.mem_univ, forall_const, Finset.sum_const_zero] using
    memLp_finsetSum Finset.univ (fun i _ => (poisson_count_memLp μ Q hQ (B i) n).const_mul (a i))

theorem poisson_linearWindow_mean (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    {ι : Type*} [Fintype ι] (B : ι → RelCompactBorelWindow E) (a : ι → ℝ) :
    (∫ ξ : PointMeasure E, (∑ i, a i * (ξ.count E (B i) : ℝ)) ∂Q) =
      ∑ i, a i * (μ (B i).carrier).toReal := by
  rw [integral_finsetSum _ (fun i _ =>
    ((poisson_count_memLp μ Q hQ (B i) 1).integrable (by simp)).const_mul (a i))]
  simp only [integral_const_mul, poisson_count_mean μ Q hQ]

theorem poisson_linearWindow_variance (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    {ι : Type*} [Fintype ι] (B : ι → RelCompactBorelWindow E)
    (hB : Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier)) (a : ι → ℝ) :
    variance (fun ξ : PointMeasure E => ∑ i, a i * (ξ.count E (B i) : ℝ)) Q =
      ∑ i, (a i)^2 * (μ (B i).carrier).toReal := by
  have hi := poisson_window_counts_comp_iIndepFun μ Q hQ B hB (fun i n => a i * (n : ℝ))
  have hv := IndepFun.variance_sum
    (s := Finset.univ) (X := fun i (ξ : PointMeasure E) => a i * (ξ.count E (B i) : ℝ))
    (fun i _ => (poisson_count_memLp μ Q hQ (B i) 2).const_mul (a i))
    (fun i _ j _ hij => hi.indepFun hij)
  have he : (∑ i, fun ξ : PointMeasure E => a i * (ξ.count E (B i) : ℝ)) =
      (fun ξ : PointMeasure E => ∑ i, a i * (ξ.count E (B i) : ℝ)) := by
    funext ξ
    simp
  rw [he] at hv
  simpa only [variance_const_mul, poisson_count_variance μ Q hQ] using hv
end WP.Probability.PoissonIntegral
