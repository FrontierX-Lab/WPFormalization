import Papers.WP.Proof.Local.AngularRewardLimit
import Papers.WP.Proof.Local.OriginalCodingScale

/-! Identify the true Kesten second moment and close the raw joint coding limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open WP Common StarFactor SourceTail CoefficientRoot VertexRoot FiniteForestCoding
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot WPQStarClassCoupling
open OrdinarySpatialCylinder WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.StationaryAnalytic StationaryLabelPair

theorem actual_block_second_moment : sigmaSq = blockMoment := by
  obtain ⟨S⟩ := sourceFamily_nonempty
  have h := (angularEnergy_limit.const_mul 2).div_const (J0 (firstJ₀Zero / 2) ^ 2)
  have ht := stoppedReward_second_limit S
  have hn : Tendsto (fun e => 2 * angularEnergy e / J0 (firstJ₀Zero / 2) ^ 2)
      (𝓝[>] 0) (𝓝 (sigmaSq / 4)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact stoppedReward_second S he
  have he := tendsto_nhds_unique hn h
  rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)] at he
  rw [he,blockMoment]
  ring

theorem actual_spine_variance : varianceRatio = spineVariance :=
  block_equiv_variance.mp actual_block_second_moment

theorem actual_coding_scale : labelRatio = 2 * cWP :=
  labelRatio_eq_scale_iff.mpr actual_block_second_moment

theorem original_raw_coding_limit : OriginalBC24RawCodingLimit :=
  original_coding_of_block_second_moment actual_block_second_moment

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
