import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeUniformDistances

/-! Transfer from the original uniform tree representation to the scalar
Brownian sphere statement. The two scaling limits are explicit premises. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC PublishedQuadrangulation

private abbrev HeadPair := C(ℝ, ℝ) × C(ℝ, ℝ)

def unitHead (p : HeadPair) : C(I, ℝ) := p.2.restrict (Set.Icc (0 : ℝ) 1)

theorem continuous_unitHead : Continuous unitHead :=
  (ContinuousMap.continuous_restrict (Set.Icc (0 : ℝ) 1)).comp continuous_snd

theorem unitHead_minimum (p : HeadPair) :
    pathNegativeMinimum (unitHead p) = -minimumLabelValue p.2 :=
  pathNegativeMinimum_at _ (originalContourLabelFirstMinimum p.2)
    (fun y => originalContourLabelFirstMinimum_min p.2 y y.property)

def unitHeadLaw : ProbabilityMeasure C(I, ℝ) := normalizedFiniteSnakeLaw.map unitHead

def unitMinimumLaw : ProbabilityMeasure ℝ := unitHeadLaw.map pathNegativeMinimum

def unitZeroRootLaw : ProbabilityMeasure ℝ :=
  ⟨(normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map originalZeroRootDistance,
    (Measure.isProbabilityMeasure_map_iff
      measurable_originalZeroRootDistance.aemeasurable).mpr inferInstance⟩

theorem published_minimum_iff_unit_laws :
    PublishedBrownianMinimumDistanceLaw ↔ unitMinimumLaw = unitZeroRootLaw := by
  rw [publishedBrownianMinimumDistanceLaw_iff_original_scalar,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  change _ ↔ (normalizedFiniteSnakeLaw.toMeasure.map unitHead).map pathNegativeMinimum =
    unitZeroRootLaw.toMeasure
  rw [Measure.map_map pathNegativeMinimum_lipschitz.continuous.measurable
    continuous_unitHead.measurable, show pathNegativeMinimum ∘ unitHead =
      (fun p : HeadPair => -minimumLabelValue p.2) from funext unitHead_minimum]
  rfl

variable (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ n, 0 ≤ a n)
  (hLabel : Tendsto (fun n => planeLabelPathLaw (a n) n) atTop (𝓝 unitHeadLaw))

include ha ha₀ hLabel in
/-- Convergence of the interpolated tree heads alone identifies the limit of
the distances from the original zero corner to a uniform vertex. -/
theorem original_zero_rank_limit_of_head :
    Tendsto (fun n => zeroRankLaw (a n) n) atTop (𝓝 unitMinimumLaw) := by
  apply (original_distance_tendsto_iff a ha unitMinimumLaw).mpr
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLabel
    pathNegativeMinimum_lipschitz.continuous
  have hMap (n : ℕ) := planeLabelPathLaw_minimum (a n) (ha₀ n) n
  simp only [hMap] at h
  exact h

include ha ha₀ hLabel in
/-- Once the head has its normalized snake limit, the missing scalar law
is equivalent to identification of just the zero-to-uniform distance limit. -/
theorem published_minimum_iff_zero_rank_limit :
    PublishedBrownianMinimumDistanceLaw ↔
      Tendsto (fun n => zeroRankLaw (a n) n) atTop (𝓝 unitZeroRootLaw) := by
  have h := original_zero_rank_limit_of_head a ha ha₀ hLabel
  rw [published_minimum_iff_unit_laws]
  exact ⟨fun e => e ▸ h, fun h' => tendsto_nhds_unique h h'⟩

include ha ha₀ hLabel in
/-- The finite root-bit discrepancy has already vanished at this scale. -/
theorem published_minimum_of_original_limits
    (hd : Tendsto (fun n => zeroRankLaw (a n) n) atTop (𝓝 unitZeroRootLaw)) :
    PublishedBrownianMinimumDistanceLaw :=
  (published_minimum_iff_zero_rank_limit a ha ha₀ hLabel).mpr hd

end WP.V5.Brownian.MeasuredReroot
