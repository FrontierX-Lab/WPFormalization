import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkAverages
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePathLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeadGaussian

/-! The original uniform labelled trees converge in the continuous head
coordinate. In particular their rescaled zero-to-uniform finite distances
converge to the negative minimum of the normalized snake. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot

open PublishedQuadrangulation PublishedQuadrangulation.OddBridge
open PublishedQuadrangulation.Mark WP.V5.Brownian.BC

private abbrev P := C(I, ℝ)

theorem markScale_tendsto : Tendsto Mark.scale atTop (𝓝 0) := by
  simpa only [Mark.scale, mul_zero, Real.sqrt_zero] using!
    (tendsto_ratio.const_mul ((3 : ℝ) / 2)).sqrt

theorem markScale_shift_tendsto :
    Tendsto (fun n => Mark.scale (n + 1)) atTop (𝓝 0) :=
  markScale_tendsto.comp (tendsto_add_atTop_nat 1)

variable {k : ℕ} (t : Fin k → I) (c : Fin k → ℝ)

private theorem markBound_tendsto :
    Tendsto (fun n => markBound c (n + 1)) atTop (𝓝 0) := by
  simpa only [markBound, zero_mul] using!
    markScale_shift_tendsto.mul_const (∑ i, |c i|)

private theorem totalBound_tendsto :
    Tendsto (fun n => totalBound c (n + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => covarianceBound c (n + 1)) atTop (𝓝 0) := by
    have h₀ := tendsto_ratio.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, covarianceBound, mul_zero, zero_div] using!
      (((h₀.const_mul 3).const_mul (∑ i, ∑ j, |c i * c j|)).div_const 2)
  simpa only [totalBound, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using!
    (((markBound_tendsto c).const_mul 2).add (((markBound_tendsto c).pow 2).add h))

private theorem gaussianTest_target :
    (∫ x, gaussianTest t c x ∂(normalizedExcursionRadialBridgeLaw.map
      originalNormalizedRadialUnitPath : Measure P)) =
      ∫ x, linearTest t c x ∂(unitHeadLaw : Measure P) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_originalNormalizedRadialUnitPath.aemeasurable
      (gaussianTest t c).continuous.measurable.aestronglyMeasurable]
  unfold linearTest
  rw [unitHeadLaw_linear_char]
  apply integral_congr_ae
  filter_upwards [unitHeadLaw_variance_nonneg k t c] with e he
  change (Real.exp (-max 0 (halfCovariance t c (originalNormalizedRadialUnitPath e))) : ℂ) = _
  simp only [halfCovariance, segmentMin_original]
  rw [max_eq_right (div_nonneg he (by norm_num)), Complex.ofReal_exp, neg_div]

/-- All finite-dimensional observations of the interpolated spatial labels
converge to the corresponding observations of the original snake head. -/
theorem planeLabel_linear_limit :
    Tendsto (fun n => ∫ x, linearTest t c x
      ∂(planeLabelPathLaw (Mark.scale (n + 1)) n : Measure P)) atTop
      (𝓝 (∫ x, linearTest t c x ∂(unitHeadLaw : Measure P))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (centeredShapeLaw_limit.comp (tendsto_add_atTop_nat 1)) (gaussianTest t c)
  rw [← gaussianTest_target]
  apply h.congr_dist
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ (totalBound_tendsto c)
  filter_upwards [(markBound_tendsto c).eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [dist_comm, dist_eq_norm]
  exact linearTest_error t c n hn.le

/-- Functional convergence under the original uniform labelled-tree input. -/
theorem original_planeLabelPathLaw_limit :
    Tendsto (fun n => planeLabelPathLaw (Mark.scale (n + 1)) n) atTop (𝓝 unitHeadLaw) :=
  tendsto_of_linear_char_general _ _ tight_plane_label_path (fun _ => planeLabel_linear_limit)

/-- The finite signed re-pointing coupling identifies the limit of the
zero-to-uniform distances with the actual negative minimum law. -/
theorem original_zeroRankLaw_minimum_limit :
    Tendsto (fun n => zeroRankLaw (Mark.scale (n + 1)) n) atTop (𝓝 unitMinimumLaw) :=
  original_zero_rank_limit_of_head _ markScale_shift_tendsto
    (fun n => (Mark.scale_pos (n + 1)).le) original_planeLabelPathLaw_limit

/-- The remaining scalar identification is precisely the limiting distance
from a fixed root to a uniformly sampled point in the continuous metric. -/
theorem published_minimum_iff_original_distance_limit :
    PublishedBrownianMinimumDistanceLaw ↔
      Tendsto (fun n => zeroRankLaw (Mark.scale (n + 1)) n) atTop (𝓝 unitZeroRootLaw) :=
  published_minimum_iff_zero_rank_limit _ markScale_shift_tendsto
    (fun n => (Mark.scale_pos (n + 1)).le) original_planeLabelPathLaw_limit

end WP.V5.Brownian.MeasuredReroot
