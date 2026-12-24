import Papers.WP.Proof.Local.FiniteFactorial.EventTV

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
universe u
namespace WP.V5.Local.Factorial.TVProof
open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.Factorial.InversionProof
variable {α : Type u} [MeasurableSpace α] [StandardBorelSpace α]

def eventObservable (B : Set (Configuration α)) (hB : MeasurableSet B) :
    BoundedBorelObservable (α := α) where
  toFun := B.indicator (fun _ => 1)
  measurable := measurable_const.indicator hB
  bounded := ⟨1, fun q => by by_cases h : q ∈ B <;> simp [Set.indicator, h]⟩

omit [StandardBorelSpace α] in
theorem uniformNorm_eventObservable_le (B : Set (Configuration α))
    (hB : MeasurableSet B) : uniformNorm (eventObservable B hB) ≤ 1 := by
  unfold uniformNorm
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨emptyConfiguration, rfl⟩⟩
  · rintro _ ⟨q, rfl⟩
    by_cases h : q ∈ B <;> simp [eventObservable, Set.indicator, h]

omit [StandardBorelSpace α] in
theorem integral_eventObservable (mu : Measure (Configuration α))
    (B : Set (Configuration α)) (hB : MeasurableSet B) :
    (∫ q, eventObservable B hB q ∂mu) = (mu B).toReal := by
  change (∫ q, B.indicator (fun _ => (1 : ℝ)) q ∂mu) = _
  simpa only [smul_eq_mul, mul_one, measureReal_def] using
    integral_indicator_const (μ := mu) (1 : ℝ) hB

theorem event_factorial_tv_bound (mu nu : Measure (Configuration α))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (M : ℕ) (hMmu : ∀ᵐ q ∂mu, q.atoms.card ≤ M)
    (hMnu : ∀ᵐ q ∂nu, q.atoms.card ≤ M)
    (B : Set (Configuration α)) (hB : MeasurableSet B) :
    |(mu B).toReal - (nu B).toReal| ≤
      ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ * (2 * (2 : ℝ) ^ j) *
        totalVariationDistance (expectedFactorialMeasure mu j) (expectedFactorialMeasure nu j) := by
  let F := eventObservable B hB
  have hm (j : ℕ) := expectedFactorialMeasure_finite mu M hMmu j
  have hn (j : ℕ) := expectedFactorialMeasure_finite nu M hMnu j
  rw [← integral_eventObservable mu B hB, ← integral_eventObservable nu B hB]
  rw [ExpectedProof.factorial_inversion mu M hMmu F,
    ExpectedProof.factorial_inversion nu M hMnu F]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 M,
        |(j.factorial : ℝ)⁻¹ * ∫ a, forwardDifference F j a ∂expectedFactorialMeasure mu j -
          (j.factorial : ℝ)⁻¹ * ∫ a, forwardDifference F j a ∂expectedFactorialMeasure nu j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have := hm j
      have := hn j
      have hc : 0 ≤ (j.factorial : ℝ)⁻¹ := by positivity
      have hb (a : Fin j → α) : |forwardDifference F j a| ≤ (2 : ℝ) ^ j := by
        calc
          _ ≤ (2 : ℝ) ^ j * uniformNorm F := Proof.forwardDifference_bound F j a
          _ ≤ (2 : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left
            (uniformNorm_eventObservable_le B hB) (by positivity)
          _ = _ := mul_one _
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      have h := abs_integral_sub_le_two_mul_tv (expectedFactorialMeasure mu j)
        (expectedFactorialMeasure nu j) (fun a => forwardDifference F j a)
        (measurable_forwardDifference F j) ((2 : ℝ) ^ j) (by positivity) hb
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hc

theorem factorial_tv_bound (mu nu : Measure (Configuration α))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (M : ℕ) (hMmu : ∀ᵐ q ∂mu, q.atoms.card ≤ M)
    (hMnu : ∀ᵐ q ∂nu, q.atoms.card ≤ M) :
    totalVariationDistance mu nu ≤
      ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ * (2 * (2 : ℝ) ^ j) *
        totalVariationDistance (expectedFactorialMeasure mu j) (expectedFactorialMeasure nu j) := by
  apply totalVariationDistance_le
  exact fun B hB => event_factorial_tv_bound mu nu M hMmu hMnu B hB

/-- Exactly the original common-cap factorial-to-law TV convergence type. -/
theorem factorial_tv_implies_law_tv
    (nu : ℕ → Measure (Configuration α)) (nulim : Measure (Configuration α))
    [∀ n, IsProbabilityMeasure (nu n)] [IsProbabilityMeasure nulim]
    (M : ℕ) (hM : ∀ n, ∀ᵐ q ∂(nu n), q.atoms.card ≤ M)
    (hMlim : ∀ᵐ q ∂nulim, q.atoms.card ≤ M)
    (ha : ∀ j ∈ Finset.Icc 1 M,
      Tendsto (fun n => totalVariationDistance
        (expectedFactorialMeasure (nu n) j) (expectedFactorialMeasure nulim j))
        atTop (𝓝 0)) :
    Tendsto (fun n => totalVariationDistance (nu n) nulim) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ∑ j ∈ Finset.Icc 1 M,
      (j.factorial : ℝ)⁻¹ * (2 * (2 : ℝ) ^ j) * totalVariationDistance
        (expectedFactorialMeasure (nu n) j) (expectedFactorialMeasure nulim j))
      atTop (𝓝 0) := by
    convert tendsto_finsetSum (Finset.Icc 1 M) (fun j hj =>
      (ha j hj).const_mul ((j.factorial : ℝ)⁻¹ * (2 * (2 : ℝ) ^ j))) using 1
    simp
  exact squeeze_zero (fun n => totalVariationDistance_nonneg (nu n) nulim)
    (fun n => factorial_tv_bound (nu n) nulim M (hM n) hMlim) hlim

end WP.V5.Local.Factorial.TVProof
