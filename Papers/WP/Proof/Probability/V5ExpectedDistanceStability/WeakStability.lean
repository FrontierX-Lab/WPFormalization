import Papers.WP.Proof.Probability.PointMeasureDilationSlutsky

/-! OWN expected-distance stability on varying probability spaces.
No additive structure, independence or desired-limit premise is introduced. -/
noncomputable section
namespace WP.Probability.ExpectedDistanceStability
open MeasureTheory Set Filter
open scoped Topology NNReal

private lemma integral_lipschitz_difference_bound_of_opens {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → E)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (U : Ω → ℝ) (hU : Integrable U μ) (hXY : ∀ ω, dist (X ω) (Y ω) ≤ U ω)
    (F : E → ℝ) (hFbounded : ∃ C, ∀ x y, dist (F x) (F y) ≤ C)
    (L : ℝ≥0) (hFlip : LipschitzWith L F) :
    |(∫ ω, F (Y ω) ∂μ)-(∫ ω, F (X ω) ∂μ)| ≤ (L : ℝ)*(∫ ω, U ω ∂μ) := by
  let fbc : BoundedContinuousFunction E ℝ :=
    { toFun := F, continuous_toFun := hFlip.continuous, map_bounded' := hFbounded }
  have hiX : Integrable (fun ω => F (X ω)) μ :=
    Integrable.of_bound (hFlip.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
      ‖fbc‖ (ae_of_all _ fun ω => fbc.norm_coe_le_norm _)
  have hiY : Integrable (fun ω => F (Y ω)) μ :=
    Integrable.of_bound (hFlip.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable
      ‖fbc‖ (ae_of_all _ fun ω => fbc.norm_coe_le_norm _)
  rw [← integral_sub hiY hiX]
  calc
    _ ≤ ∫ ω, |F (Y ω)-F (X ω)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => F (Y ω)-F (X ω))
    _ ≤ ∫ ω, (L : ℝ)*U ω ∂μ := by
      apply integral_mono (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hiY.sub hiX).norm)
        (hU.const_mul (L : ℝ))
      intro ω
      simpa only [Real.dist_eq] using hFlip.dist_le_mul_of_le
        (show dist (Y ω) (X ω) ≤ U ω by simpa only [dist_comm] using hXY ω)
    _ = _ := integral_const_mul _ _

/-- On arbitrary varying source spaces, a genuine integrable expected metric
error tending to zero preserves weak convergence. -/
theorem lawConverges_of_expected_distance_of_opens {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → E) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → E) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z Q)
    (U : (n : ℕ) → Ω n → ℝ) (hU : ∀ n, Integrable (U n) (μ n))
    (hXY : ∀ n ω, dist (X n ω) (Y n ω) ≤ U n ω)
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂μ n) atTop (𝓝 0))
    (hLaw : LawConverges μ X Q Z) : LawConverges μ Y Q Z := by
  apply (lawConverges_iff_tendstoInDistribution μ Y Q Z hY hZ).mpr
  refine ⟨hY,hZ,?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro F hFbounded ⟨L,hFlip⟩
  let fbc : BoundedContinuousFunction E ℝ := { toFun := F, continuous_toFun := hFlip.continuous, map_bounded' := hFbounded }
  have hbase := hLaw fbc
  change Tendsto (fun n => ∫ ω, F (X n ω) ∂μ n) atTop (𝓝 (∫ ω, F (Z ω) ∂Q)) at hbase
  have hdiff : Tendsto (fun n => (∫ ω, F (Y n ω) ∂μ n)-(∫ ω, F (X n ω) ∂μ n))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => integral_lipschitz_difference_bound_of_opens
      (μ n) (X n) (Y n) (hX n) (hY n) (U n) (hU n) (hXY n) F hFbounded L hFlip)
    simpa only [mul_zero] using hmean.const_mul (L : ℝ)
  have hmap (n : ℕ) : (∫ x, F x ∂(μ n).map (Y n))=∫ ω, F (Y n ω) ∂μ n :=
    integral_map (hY n) hFlip.continuous.aestronglyMeasurable
  have hmapQ : (∫ x, F x ∂Q.map Z)=∫ ω, F (Z ω) ∂Q :=
    integral_map hZ hFlip.continuous.aestronglyMeasurable
  simpa only [ProbabilityMeasure.coe_mk,hmap,hmapQ,sub_add_cancel,zero_add]
    using hdiff.add hbase

lemma integral_lipschitz_difference_bound {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → E)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (U : Ω → ℝ) (hU : Integrable U μ) (hXY : ∀ ω, dist (X ω) (Y ω) ≤ U ω)
    (F : E → ℝ) (hFbounded : ∃ C, ∀ x y, dist (F x) (F y) ≤ C)
    (L : ℝ≥0) (hFlip : LipschitzWith L F) :
    |(∫ ω, F (Y ω) ∂μ)-(∫ ω, F (X ω) ∂μ)| ≤ (L : ℝ)*(∫ ω, U ω ∂μ) :=
  integral_lipschitz_difference_bound_of_opens μ X Y hX hY U hU hXY F hFbounded L hFlip

theorem lawConverges_of_expected_distance {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → E) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → E) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z Q)
    (U : (n : ℕ) → Ω n → ℝ) (hU : ∀ n, Integrable (U n) (μ n))
    (hXY : ∀ n ω, dist (X n ω) (Y n ω) ≤ U n ω)
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂μ n) atTop (𝓝 0))
    (hLaw : LawConverges μ X Q Z) : LawConverges μ Y Q Z :=
  lawConverges_of_expected_distance_of_opens μ X Y Q Z hX hY hZ U hU hXY hmean hLaw

end WP.Probability.ExpectedDistanceStability
