import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.FullRN

/-! Normalization statements on the SAME fixed native measures. The remaining
raw-q and first-moment obligations are stated explicitly; probability is
never inferred merely from a density formula or a different tree law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

theorem finiteForestLaw_probability [IsProbabilityMeasure ordinaryChildLaw]
    (hraw0 : biasedRootPatchMeasure univ ≠ 0) (hrawtop : biasedRootPatchMeasure univ ≠ ∞) :
    IsProbabilityMeasure finiteForestLaw := by
  letI := rootDecorationQ_probability hraw0 hrawtop
  constructor
  rw [finiteForestLaw,Measure.bind_apply MeasurableSet.univ
    measurable_attachOrdinaryChildren.aemeasurable]
  have he : (fun d : RootDecoration => attachOrdinaryChildren d univ) = fun _ => (1 : ℝ≥0∞) := by
    funext d
    unfold attachOrdinaryChildren
    exact measure_univ
  rw [he,lintegral_one,measure_univ]

theorem finiteConditionedForestLaw_probability [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hraw0 : biasedRootPatchMeasure univ ≠ 0) (hrawtop : biasedRootPatchMeasure univ ≠ ∞)
    (hZ0 : rootNormalizer n ≠ 0) : IsProbabilityMeasure (finiteConditionedForestLaw n) := by
  letI := finiteForestLaw_probability hraw0 hrawtop
  constructor
  rw [finiteConditionedForestLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hZ0 (measure_ne_top _ _)

theorem finiteCompleteLaw_probability [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hraw0 : biasedRootPatchMeasure univ ≠ 0) (hrawtop : biasedRootPatchMeasure univ ≠ ∞)
    (hZ0 : rootNormalizer n ≠ 0) : IsProbabilityMeasure (finiteCompleteLaw n) := by
  letI := finiteConditionedForestLaw_probability n hraw0 hrawtop hZ0
  unfold finiteCompleteLaw
  infer_instance

theorem infiniteCompleteDecorationLaw_probability [IsProbabilityMeasure ordinaryChildLaw]
    (hraw0 : biasedRootPatchMeasure univ ≠ 0) (hrawtop : biasedRootPatchMeasure univ ≠ ∞)
    (hEtop : expectedChildren ≠ ∞) : IsProbabilityMeasure infiniteCompleteDecorationLaw := by
  letI := rootDecorationQ_probability hraw0 hrawtop
  have hE0 : expectedChildren ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by exact zero_lt_one) expectedChildren_ge_one)
  letI := sizeBiasedRootQ_probability hE0 hEtop
  constructor
  rw [infiniteCompleteDecorationLaw,Measure.bind_apply MeasurableSet.univ
    measurable_attachCompleteDecoration.aemeasurable]
  have he : (fun d : RootDecoration => attachCompleteDecoration d univ) = fun _ => (1 : ℝ≥0∞) := by
    funext d
    exact @measure_univ _ _ (completeDecorationKernel d) (inferInstance)
  rw [he,lintegral_one,measure_univ]

theorem completeCode_cemetery_iff (n : ℕ) (d : FiniteForestSeed) (hsize : forestLeafCount d = n) :
    completeCode n d = Sum.inl () ↔ ∀ I : BlackPort d.1, (d.2.2 I).1.numLeaves ≤ n/2 := by
  constructor
  · intro hc I
    by_contra h
    have hb : n/2 < (d.2.2 I).1.numLeaves := by omega
    rw [completeCode_of_big n d hsize I hb] at hc
    cases hc
  · intro h
    apply completeCodePorts_of_none
    intro I _
    exact Nat.not_lt_of_ge (h I)

end WP.V5.Brownian.BC.StarFactor
