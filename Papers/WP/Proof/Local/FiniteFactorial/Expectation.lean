import Papers.WP.Proof.Local.FiniteFactorial.FactorialKernel
import Papers.WP.Proof.Local.FiniteFactorial.BindIntegral
import Papers.WP.Proof.Local.FiniteFactorial.FiniteDifference

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof
variable {α : Type u} [MeasurableSpace α] [StandardBorelSpace α]

theorem expectedFactorialMeasure_univ_le (nu : Measure (Configuration α))
    [IsProbabilityMeasure nu] (M : ℕ) (hM : ∀ᵐ q ∂nu, q.atoms.card ≤ M) (j : ℕ) :
    expectedFactorialMeasure nu j univ ≤ (M.descFactorial j : ℝ≥0∞) := by
  rw [expectedFactorialMeasure,
    Measure.bind_apply MeasurableSet.univ (measurable_orderedFactorialMeasure j).aemeasurable]
  apply lintegral_le_const
  filter_upwards [hM] with q hq
  rw [orderedFactorialMeasure_univ]
  exact_mod_cast Nat.descFactorial_le j hq

theorem expectedFactorialMeasure_finite (nu : Measure (Configuration α))
    [IsProbabilityMeasure nu] (M : ℕ) (hM : ∀ᵐ q ∂nu, q.atoms.card ≤ M) (j : ℕ) :
    IsFiniteMeasure (expectedFactorialMeasure nu j) := by
  constructor
  exact (expectedFactorialMeasure_univ_le nu M hM j).trans_lt (ENNReal.natCast_lt_top _)

theorem integrable_forwardDifference_expected (nu : Measure (Configuration α))
    [IsProbabilityMeasure nu] (M : ℕ) (hM : ∀ᵐ q ∂nu, q.atoms.card ≤ M)
    (F : BoundedBorelObservable (α := α)) (j : ℕ) :
    Integrable (fun a => forwardDifference F j a) (expectedFactorialMeasure nu j) := by
  let := expectedFactorialMeasure_finite nu M hM j
  apply Integrable.of_bound
    (measurable_forwardDifference F j).stronglyMeasurable.aestronglyMeasurable
    ((2 : ℝ) ^ j * uniformNorm F)
  exact ae_of_all _ fun a => by
    simpa only [Real.norm_eq_abs] using
      WP.V5.Local.Factorial.Proof.forwardDifference_bound F j a

/-- The full original expectation identity, with only the original standard
Borel atom space, probability law and almost-everywhere atom bound. -/
theorem factorial_inversion (nu : Measure (Configuration α)) [IsProbabilityMeasure nu]
    (M : ℕ) (hM : ∀ᵐ q ∂nu, q.atoms.card ≤ M)
    (F : BoundedBorelObservable (α := α)) :
    (∫ q, F q ∂nu) = F emptyConfiguration +
      ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
        ∫ a, forwardDifference F j a ∂expectedFactorialMeasure nu j := by
  have hI (j : ℕ) := integrable_forwardDifference_expected nu M hM F j
  have hInner (j : ℕ) : Integrable
      (fun q => ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j) nu :=
    integrable_integral_bind nu (fun q => orderedFactorialMeasure q j)
      (measurable_orderedFactorialMeasure j) _ (hI j)
  have hEq (j : ℕ) :
      (∫ a, forwardDifference F j a ∂expectedFactorialMeasure nu j) =
        ∫ q, ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j ∂nu :=
    integral_bind nu (fun q => orderedFactorialMeasure q j)
      (measurable_orderedFactorialMeasure j) _ (hI j)
  have hTerm (j : ℕ) : Integrable
      (fun q => (j.factorial : ℝ)⁻¹ *
        ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j) nu :=
    (hInner j).const_mul _
  have hSum := integrable_finsetSum (Finset.Icc 1 M) (fun j _ => hTerm j)
  calc
    (∫ q, F q ∂nu) = ∫ q, F emptyConfiguration +
        ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
          ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j ∂nu := by
      apply integral_congr_ae
      exact hM.mono fun q hq => pointwise_factorial_inversion F q M hq
    _ = (∫ _q : Configuration α, F emptyConfiguration ∂nu) +
        ∫ q, ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
          ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j ∂nu :=
      integral_add (integrable_const _) hSum
    _ = F emptyConfiguration +
        ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
          ∫ q, ∫ a, forwardDifference F j a ∂orderedFactorialMeasure q j ∂nu := by
      rw [integral_finsetSum _ (fun j _ => hTerm j)]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, integral_const_mul]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← hEq j]

end WP.V5.Local.Factorial.ExpectedProof
