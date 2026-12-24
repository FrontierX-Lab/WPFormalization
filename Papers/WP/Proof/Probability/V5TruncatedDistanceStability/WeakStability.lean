import Papers.WP.Proof.Probability.PointMeasureDilationSlutsky

/-! OWN truncated-metric weak stability. Finite initial random terms need
no additional moment hypothesis; no new metric or classical leaf is used. -/
noncomputable section
namespace WP.Probability.TruncatedDistanceStability
open MeasureTheory Set Filter
open scoped Topology NNReal

lemma bounded_lipschitz_truncated_bound {E : Type*} [PseudoMetricSpace E]
    (F : E → ℝ) (M : ℝ) (hM : ∀ x y, dist (F x) (F y) ≤ M)
    (L : ℝ≥0) (hL : LipschitzWith L F) (x y : E) :
    |F x-F y| ≤ max (L : ℝ) M * min 1 (dist x y) := by
  by_cases h : 1 ≤ dist x y
  · rw [min_eq_left h,mul_one]
    exact (show |F x-F y| ≤ M by simpa only [Real.dist_eq] using hM x y).trans (le_max_right _ _)
  · rw [min_eq_right (le_of_not_ge h)]
    have hh : |F x-F y| ≤ (L : ℝ)*dist x y := by simpa only [Real.dist_eq] using hL.dist_le_mul x y
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

private lemma integral_truncated_difference_bound_of_opens {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → E)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (U : Ω → ℝ) (hU : Integrable U μ) (hXY : ∀ ω, min 1 (dist (X ω) (Y ω)) ≤ U ω)
    (F : E → ℝ) (M : ℝ) (hM : ∀ x y, dist (F x) (F y) ≤ M)
    (L : ℝ≥0) (hL : LipschitzWith L F) :
    |(∫ ω, F (Y ω) ∂μ)-(∫ ω, F (X ω) ∂μ)| ≤ max (L : ℝ) M*(∫ ω, U ω ∂μ) := by
  let fbc : BoundedContinuousFunction E ℝ :=
    { toFun := F, continuous_toFun := hL.continuous, map_bounded' := ⟨M,hM⟩ }
  have hiX : Integrable (fun ω => F (X ω)) μ :=
    Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
      ‖fbc‖ (ae_of_all _ fun ω => fbc.norm_coe_le_norm _)
  have hiY : Integrable (fun ω => F (Y ω)) μ :=
    Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable
      ‖fbc‖ (ae_of_all _ fun ω => fbc.norm_coe_le_norm _)
  rw [←integral_sub hiY hiX]
  calc
    _ ≤ ∫ ω, |F (Y ω)-F (X ω)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => F (Y ω)-F (X ω))
    _ ≤ ∫ ω, max (L : ℝ) M*U ω ∂μ := by
      apply integral_mono (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hiY.sub hiX).norm)
        (hU.const_mul _)
      intro ω
      apply (bounded_lipschitz_truncated_bound F M hM L hL (Y ω) (X ω)).trans
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using hXY ω)
        ((show (0 : ℝ) ≤ L by exact L.property).trans (le_max_left _ _))
    _ = _ := integral_const_mul _ _

theorem lawConverges_of_expected_truncated_distance_of_opens {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → E) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → E) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z Q)
    (U : (n : ℕ) → Ω n → ℝ) (hU : ∀ n, Integrable (U n) (μ n))
    (hXY : ∀ n ω, min 1 (dist (X n ω) (Y n ω)) ≤ U n ω)
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂μ n) atTop (𝓝 0))
    (hLaw : LawConverges μ X Q Z) : LawConverges μ Y Q Z := by
  apply (lawConverges_iff_tendstoInDistribution μ Y Q Z hY hZ).mpr
  refine ⟨hY,hZ,?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro F hFbounded ⟨L,hL⟩
  let fbc : BoundedContinuousFunction E ℝ :=
    { toFun := F, continuous_toFun := hL.continuous, map_bounded' := hFbounded }
  have hbase := hLaw fbc
  change Tendsto (fun n => ∫ ω, F (X n ω) ∂μ n) atTop (𝓝 (∫ ω, F (Z ω) ∂Q)) at hbase
  obtain ⟨M,hM⟩ := hFbounded
  have hdiff : Tendsto (fun n => (∫ ω, F (Y n ω) ∂μ n)-(∫ ω, F (X n ω) ∂μ n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => integral_truncated_difference_bound_of_opens
      (μ n) (X n) (Y n) (hX n) (hY n) (U n) (hU n) (hXY n) F M hM L hL)
    simpa only [mul_zero] using hmean.const_mul (max (L : ℝ) M)
  have hmap (n : ℕ) : (∫ x, F x ∂(μ n).map (Y n))=∫ ω, F (Y n ω) ∂μ n :=
    integral_map (hY n) hL.continuous.aestronglyMeasurable
  have hmapQ : (∫ x, F x ∂Q.map Z)=∫ ω, F (Z ω) ∂Q :=
    integral_map hZ hL.continuous.aestronglyMeasurable
  simpa only [ProbabilityMeasure.coe_mk,hmap,hmapQ,sub_add_cancel,zero_add] using hdiff.add hbase

lemma integral_truncated_difference_bound {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → E)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (U : Ω → ℝ) (hU : Integrable U μ) (hXY : ∀ ω, min 1 (dist (X ω) (Y ω)) ≤ U ω)
    (F : E → ℝ) (M : ℝ) (hM : ∀ x y, dist (F x) (F y) ≤ M)
    (L : ℝ≥0) (hL : LipschitzWith L F) :
    |(∫ ω, F (Y ω) ∂μ)-(∫ ω, F (X ω) ∂μ)| ≤ max (L : ℝ) M*(∫ ω, U ω ∂μ) :=
  integral_truncated_difference_bound_of_opens μ X Y hX hY U hU hXY F M hM L hL

theorem lawConverges_of_expected_truncated_distance {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → E) (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Z : Ωlimit → E) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hZ : AEMeasurable Z Q)
    (U : (n : ℕ) → Ω n → ℝ) (hU : ∀ n, Integrable (U n) (μ n))
    (hXY : ∀ n ω, min 1 (dist (X n ω) (Y n ω)) ≤ U n ω)
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂μ n) atTop (𝓝 0))
    (hLaw : LawConverges μ X Q Z) : LawConverges μ Y Q Z :=
  lawConverges_of_expected_truncated_distance_of_opens μ X Y Q Z hX hY hZ U hU hXY hmean hLaw

end WP.Probability.TruncatedDistanceStability
