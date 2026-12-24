import Papers.WP.Proof.Probability.Laplace.PointMeasureCoordinates

noncomputable section

namespace WP.Probability

open MeasureTheory
open scoped BigOperators CompactlySupported NNReal

/-- A finite sum of nonnegative compactly supported tests, with natural multiplicities. -/
def nonnegativeTestSum {I : Type*} (s : Finset I) (a : I → ℕ)
    (f : I → NonnegativeCompactTest) : NonnegativeCompactTest :=
  ⟨∑ i ∈ s, (a i : ℝ) • (f i).val, fun x => by
    simp only [CompactlySupportedContinuousMap.sum_apply,
      CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ((f i).property x)⟩

@[simp]
lemma nonnegativeTestSum_apply {I : Type*} (s : Finset I) (a : I → ℕ)
    (f : I → NonnegativeCompactTest) (x : ℝ≥0) :
    (nonnegativeTestSum s a f).val x = ∑ i ∈ s, (a i : ℝ) * (f i).val x := by
  simp only [nonnegativeTestSum, CompactlySupportedContinuousMap.sum_apply,
    CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]

lemma integral_nonnegativeTestSum {I : Type*} (s : Finset I) (a : I → ℕ)
    (f : I → NonnegativeCompactTest) (ξ : PointMeasure ℝ≥0) :
    (∫ x, (nonnegativeTestSum s a f).val x ∂ξ.toMeasure) =
      ∑ i ∈ s, (a i : ℝ) * ∫ x, (f i).val x ∂ξ.toMeasure := by
  simp only [nonnegativeTestSum_apply]
  have hi (i : I) : Integrable (fun x => (f i).val x) ξ.toMeasure :=
    (f i).val.continuous.integrable_of_hasCompactSupport (f i).val.hasCompactSupport
  rw [integral_finsetSum s (fun i _ => (hi i).const_mul (a i : ℝ))]
  simp only [integral_const_mul]

/-- Finite monomials in genuine Laplace coordinates are themselves genuine Laplace tests. -/
theorem pointMeasureLaplaceCoordinates_finset_prod_pow {I : Type*} (s : Finset I)
    (a : I → ℕ) (f : I → NonnegativeCompactTest) (ξ : PointMeasure ℝ≥0) :
    (∏ i ∈ s, (pointMeasureLaplaceCoordinates ξ (f i) : ℝ) ^ a i) =
      PoissonCluster.laplaceObservable (nonnegativeTestSum s a f).val ξ := by
  simp only [pointMeasureLaplaceCoordinates, PoissonCluster.laplaceObservable,
    ← Real.exp_nat_mul, ← Real.exp_sum, integral_nonnegativeTestSum, mul_neg,
    Finset.sum_neg_distrib]

end WP.Probability
