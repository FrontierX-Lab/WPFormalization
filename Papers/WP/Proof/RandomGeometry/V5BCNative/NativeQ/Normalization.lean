import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.NormalizerPositivity

/-! Native normalization after PROVING the nonzero-mass obligations. Only
finite raw-q mass and the genuinely remaining first-moment condition remain;
no finite-size root event or RN result is a Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeQ
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

theorem rootPatchQ_probability_of_finite (ht : biasedRootPatchMeasure univ ≠ ∞) :
    IsProbabilityMeasure rootPatchQ := rootPatchQ_probability raw_biased_mass_ne_zero ht

theorem rootDecorationQ_probability_of_finite (ht : biasedRootPatchMeasure univ ≠ ∞) :
    IsProbabilityMeasure rootDecorationQ := rootDecorationQ_probability raw_biased_mass_ne_zero ht

theorem expectedChildren_pos_of_finite (ht : biasedRootPatchMeasure univ ≠ ∞) :
    0 < expectedChildren := by
  letI := rootDecorationQ_probability_of_finite ht
  exact lt_of_lt_of_le zero_lt_one expectedChildren_ge_one

theorem finiteCompleteLaw_probability_of_finite [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (ht : biasedRootPatchMeasure univ ≠ ∞) :
    IsProbabilityMeasure (finiteCompleteLaw n) :=
  finiteCompleteLaw_probability n raw_biased_mass_ne_zero ht (ne_of_gt (rootNormalizer_pos n hn ht))

theorem infiniteCompleteLaw_probability_of_finite [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hEtop : expectedChildren ≠ ∞) :
    IsProbabilityMeasure infiniteCompleteDecorationLaw :=
  infiniteCompleteDecorationLaw_probability raw_biased_mass_ne_zero ht hEtop

theorem full_root_RN_of_finite (n : ℕ) (ht : biasedRootPatchMeasure univ ≠ ∞)
    (hEtop : expectedChildren ≠ ∞) :
    finiteCompleteLaw n =
      (infiniteCompleteDecorationLaw.withDensity (rootLikelihood n)).map Sum.inr +
        rootCemeteryMass n • Measure.dirac (Sum.inl ()) :=
  actual_full_root_RN n (ne_of_gt (expectedChildren_pos_of_finite ht)) hEtop

theorem root_likelihood_integral_add_cemetery [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (ht : biasedRootPatchMeasure univ ≠ ∞)
    (hEtop : expectedChildren ≠ ∞) :
    (∫⁻ d, rootLikelihood n d ∂infiniteCompleteDecorationLaw) + rootCemeteryMass n = 1 := by
  letI := finiteCompleteLaw_probability_of_finite n hn ht
  have h := congrArg (fun μ : Measure CompleteWithCemetery => μ univ) (full_root_RN_of_finite n ht hEtop)
  rw [measure_univ,Measure.add_apply,
    Measure.map_apply measurable_inr MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one] at h
  exact h.symm

theorem root_likelihood_integral_le_one [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (ht : biasedRootPatchMeasure univ ≠ ∞)
    (hEtop : expectedChildren ≠ ∞) :
    (∫⁻ d, rootLikelihood n d ∂infiniteCompleteDecorationLaw) ≤ 1 := by
  calc
    _ ≤ (∫⁻ d, rootLikelihood n d ∂infiniteCompleteDecorationLaw) + rootCemeteryMass n :=
      le_add_right le_rfl
    _ = 1 := root_likelihood_integral_add_cemetery n hn ht hEtop

end WP.V5.Brownian.BC.NativeQ
