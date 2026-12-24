import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixCoupling.Carrier

/-! Exact maximal coupling of the SAME finite live/cemetery prefix pushforward
and full infinite-side-tree prefix law. Probability proofs are local to this
proof; no probability-wrapper DATA is introduced into its statement. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.NativePrefixCoupling
open Common Common.Followup MeasurePrefixTV

/-- N is the positive NONROOT leaf count; total leaves are N+1. The product
coupling has the exact original raw measures as marginals and mismatch is the
original supremum-of-events TV, with no factor two. -/
theorem actual_prefix_maximal_coupling (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    ∃ R : Measure (FullPrefixCarrier h × FullPrefixCarrier h),
      IsProbabilityMeasure R ∧
      R.map Prod.fst = finiteActualPrefixLaw θ.val N h ∧
      R.map Prod.snd = infinitePrefixMeasure θ h ∧
      R.real {p | p.1 ≠ p.2} = prefixEventTV θ N h := by
  let P : ProbabilityMeasure (FullPrefixCarrier h) :=
    ⟨finiteActualPrefixLaw θ.val N h, finitePrefixMeasure_probability θ N h hN⟩
  let Q : ProbabilityMeasure (FullPrefixCarrier h) :=
    ⟨infinitePrefixMeasure θ h, infinitePrefixMeasure_probability θ h⟩
  obtain ⟨R, hf, hs, he⟩ := WP.V5.Brownian.Classical.maximal_coupling P Q
  exact ⟨R.toMeasure, R.prop, hf, hs, he⟩

/-- This is the same original infinite Source's cylinder pushforward, not an
unidentified replacement law on angle counts. -/
theorem actual_prefix_coupling_with_source (θ : SpineType) (S : ClassicalSpineSource θ)
    (N h : ℕ) (hN : 0 < N) :
    ∃ R : Measure (FullPrefixCarrier h × FullPrefixCarrier h),
      IsProbabilityMeasure R ∧
      R.map Prod.fst = (fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h) ∧
      R.map Prod.snd = S.probability.map
        (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)) ∧
      R.real {p | p.1 ≠ p.2} = prefixEventTV θ N h := by
  obtain ⟨R, hR, hf, hs, he⟩ := actual_prefix_maximal_coupling θ N h hN
  refine ⟨R, hR, ?_, ?_, he⟩
  · rw [hf]
    exact (finiteActualPrefixLaw_pushforward θ.val N h).symm
  · rw [hs]
    exact GrowingPrefixTV.infinitePrefixProbability_original_source θ S h

/-- An actual source exists at every allowed initial angle, including zero.
No source-existence or coupling conclusion is assumed as a field. -/
theorem actual_source_prefix_coupling (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    ∃ S : ClassicalSpineSource θ,
    ∃ R : Measure (FullPrefixCarrier h × FullPrefixCarrier h),
      IsProbabilityMeasure R ∧
      R.map Prod.fst = (fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h) ∧
      R.map Prod.snd = S.probability.map
        (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)) ∧
      R.real {p | p.1 ≠ p.2} = prefixEventTV θ N h := by
  obtain ⟨S⟩ := classical_spine_source_exists θ
  exact ⟨S, actual_prefix_coupling_with_source θ S N h hN⟩

end WP.V5.Brownian.BC.NativePrefixCoupling
