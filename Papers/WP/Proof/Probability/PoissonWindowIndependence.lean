import Papers.WP.Proof.Probability.PoissonIntegralBound

noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- Finite disjoint-window independence follows from the original actual PPP law,
including an empty family and windows of zero intensity. -/
theorem poisson_window_counts_iIndepFun (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    {ι : Type*} [Fintype ι] (B : ι → RelCompactBorelWindow E)
    (hB : Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier)) :
    iIndepFun (fun i (ξ : PointMeasure E) => ξ.count E (B i)) (Q : Measure (PointMeasure E)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hd : DisjointWindows E (fun i => B (e i)) :=
    fun i j hij => hB (fun he => hij (e.injective he))
  have hl (i : Fin (Fintype.card ι)) :=
    poisson_pointMeasure_window_count_hasLaw E μ Q hQ (B (e i))
  have hi : iIndepFun (fun i (ξ : PointMeasure E) => ξ.count E (B (e i)))
      (Q : Measure (PointMeasure E)) := by
    apply (iIndepFun_iff_hasLaw_pi_pi hl).mpr
    exact hQ _ (fun i => B (e i)) hd
  exact iIndepFun.of_precomp e.surjective hi

/-- Applying arbitrary measurable functions to those true counts preserves independence. -/
theorem poisson_window_counts_comp_iIndepFun (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E μ Q)
    {ι : Type*} [Fintype ι] (B : ι → RelCompactBorelWindow E)
    (hB : Pairwise (fun i j => Disjoint (B i).carrier (B j).carrier))
    (g : ι → ℕ → ℝ) :
    iIndepFun (fun i (ξ : PointMeasure E) => g i (ξ.count E (B i)))
      (Q : Measure (PointMeasure E)) :=
  (poisson_window_counts_iIndepFun μ Q hQ B hB).comp g (fun _ => Measurable.of_discrete)
end WP.Probability.PoissonIntegral
