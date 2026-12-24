import Papers.WP.Proof.Local.OriginalVarianceLink
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOriginalJointCodingOfContinuousLabels

/-! Reduce the raw coding limit to a single scalar identity for the original Kesten block. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open WP Common StarFactor SourceTail CoefficientRoot VertexRoot FiniteForestCoding
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot WPQStarClassCoupling
open OrdinarySpatialCylinder WP.V5.Brownian.AnalyticClosure

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem scaledSnake_exact_law :
    scaledSnakeProbability = normalizedFiniteSnakeLaw.map (fun w =>
      ((originalBCContourHeightScale • w.1).comp contourIntervalInclusion,
        (labelRatio • w.2).comp contourIntervalInclusion)) := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold scaledSnakeProbability unitSnakePairLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_snakeScale.measurable continuous_unitSnakePair.measurable]
  rfl

theorem original_joint_paths_with_variance :
    Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n + 1) (Nat.succ_pos n)).map
      (fun t => (finiteNormalizedContourHeight t.val, continuousActualOrdinaryLabelPath (n + 1) t)))
      atTop (𝓝 (normalizedFiniteSnakeLaw.map (fun w =>
        ((originalBCContourHeightScale • w.1).comp contourIntervalInclusion,
          (labelRatio • w.2).comp contourIntervalInclusion)))) := by
  rw [← scaledSnake_exact_law]
  exact strict_joint_interpolated_limit

theorem original_coding_of_block_second_moment
    (h : sigmaSq = blockMoment) : OriginalBC24RawCodingLimit := by
  apply actual_OriginalBC24RawCodingLimit_of_continuous_labels
  rw [← labelRatio_eq_scale_iff.mpr h]
  exact original_joint_paths_with_variance

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
