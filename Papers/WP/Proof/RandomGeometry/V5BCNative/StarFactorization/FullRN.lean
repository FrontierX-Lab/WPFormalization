import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.RootLiveFormula

/-! Exact full native blob-star RN identity, including the genuine event of
no child larger than n/2. The normalizer and q-moment asymptotics remain
separate obligations; neither is a field of a classical Source. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

theorem measurableSet_cemetery :
    MeasurableSet ({Sum.inl ()} : Set CompleteWithCemetery) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · simpa using (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit))
  · have he : (Sum.inr : CompleteDecoration → CompleteWithCemetery) ⁻¹' {Sum.inl ()} = ∅ := by
      ext x
      simp
    rw [he]
    exact MeasurableSet.empty

theorem finiteCompleteLaw_cemetery (n : ℕ) :
    finiteCompleteLaw n {Sum.inl ()} = rootCemeteryMass n := by
  rw [finiteCompleteLaw,Measure.map_apply (measurable_completeCode n) measurableSet_cemetery]
  rfl

open Classical in
theorem complete_set_decomposition (A : Set CompleteWithCemetery) :
    A = (if Sum.inl () ∈ A then {Sum.inl ()} else ∅) ∪
      ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' (Sum.inr ⁻¹' A)) := by
  classical
  ext x
  cases x with
  | inl u => cases u; simp
  | inr x => simp

open Classical in
theorem finiteCompleteLaw_decomposition (n : ℕ) (A : Set CompleteWithCemetery)
    (hA : MeasurableSet A) :
    finiteCompleteLaw n A =
      (if Sum.inl () ∈ A then rootCemeteryMass n else 0) +
        finiteCompleteLaw n ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' (Sum.inr ⁻¹' A)) := by
  classical
  have hI := measurableSet_inr_image (Sum.inr ⁻¹' A) (hA.preimage measurable_inr)
  have hd : Disjoint (if Sum.inl () ∈ A then ({Sum.inl ()} : Set CompleteWithCemetery) else ∅)
      ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' (Sum.inr ⁻¹' A)) := by
    by_cases h : Sum.inl () ∈ A <;> simp [h]
  calc
    finiteCompleteLaw n A = finiteCompleteLaw n
        ((if Sum.inl () ∈ A then {Sum.inl ()} else ∅) ∪
          ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' (Sum.inr ⁻¹' A))) := by
      congr 1
      exact complete_set_decomposition A
    _ = _ := by
      rw [measure_union hd hI]
      by_cases h : Sum.inl () ∈ A <;> simp [h,finiteCompleteLaw_cemetery]

theorem actual_full_root_RN (n : ℕ) (hE0 : expectedChildren ≠ 0)
    (hEtop : expectedChildren ≠ ∞) :
    finiteCompleteLaw n =
      (infiniteCompleteDecorationLaw.withDensity (rootLikelihood n)).map Sum.inr +
        rootCemeteryMass n • Measure.dirac (Sum.inl ()) := by
  ext A hA
  rw [finiteCompleteLaw_decomposition n A hA,Measure.add_apply,
    Measure.map_apply measurable_inr hA,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ hA,
    finiteCompleteLaw_live_RN n hE0 hEtop (Sum.inr ⁻¹' A) (hA.preimage measurable_inr)]
  classical
  by_cases h : Sum.inl () ∈ A <;> simp [h,add_comm]

end WP.V5.Brownian.BC.StarFactor
