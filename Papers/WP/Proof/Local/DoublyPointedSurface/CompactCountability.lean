import Papers.WP.Proof.Local.BallBorel.FiniteBallNets
import Papers.WP.Proof.Local.BallBorel.RoundedBallData
import Papers.WP.Proof.Geometry.CompactFiniteApproximation
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology

/-! Separability of the original compact pointed measured GHP space. The
countable codes use genuine finite rooted metrics, and the finite weight
approximation keeps the same original compact measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

namespace WP.V5.Local.DoubleSurface
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.Local.BallBorel

private def finiteGridCode :=
  Σ (_ : ℕ) (n : ℕ), FiniteDistanceMatrix (n+1) × (Fin (n+1) → ℕ)

private instance : Countable finiteGridCode := by
  unfold finiteGridCode
  infer_instance

private def gridMesh (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem gridMesh_pos (k : ℕ) : 0 < gridMesh k := by
  unfold gridMesh
  positivity

private def reconstructGrid (c : finiteGridCode) : CompactGHP :=
  let ε := gridMesh c.1
  toCompactGHP (finiteMeasuredBall c.2.1 ε (gridMesh_pos c.1) c.2.2.1 c.2.2.2
    (ε / ((c.2.1 + 1 : ℕ) : ℝ)))

private theorem denseRange_reconstructGrid : DenseRange reconstructGrid := by
  let : MetricSpace CompactGHP := compactClassMetric
  rw [Metric.denseRange_iff]
  intro Z r hr
  obtain ⟨X,rfl⟩ := Quot.exists_rep Z
  have hLimit : Tendsto (fun k : ℕ => 5 * gridMesh k) atTop (𝓝 0) := by
    simpa only [gridMesh, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 : ℝ)
  obtain ⟨k,hk⟩ := (hLimit.eventually (Iio_mem_nhds hr)).exists
  let ε := gridMesh k
  have hε := gridMesh_pos k
  obtain ⟨n, centers, assign, hRoot, hAssign, hNear⟩ := WP.V5.MeasuredGeometry.exists_borel_finite_net X.root hε
  let η := ε / ((n+1 : ℕ) : ℝ)
  let ν := X.measure.map assign
  let d := roundedDistanceMatrix centers ε hε
  let w := roundedWeights ν η
  let Y := finiteMeasuredBall n ε hε d w η
  refine ⟨⟨k,n,d,w⟩,?_⟩
  change compactGHPDistance (toCompactGHP X) (toCompactGHP Y) < r
  have hBridge : compactGHPDistance (toCompactGHP X) (toCompactGHP Y) =
      compactGHP X.toPointedMeasured Y.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq X Y
  rw [hBridge]
  refine lt_of_le_of_lt ?_ hk
  refine compactGHP_le_of_label_approximation X Y X.measure id assign centers id 0 hε hRoot rfl
    ?_ Function.surjective_id Function.surjective_id (fun z => (hNear z).le) measurable_id
    hAssign Measure.map_id ?_
  · intro i j
    exact abs_dist_sub_roundedDistanceMatrix centers ε hε i j
  · intro s _
    exact roundedMeasure_comparison_totalMesh ν hε s

/-- Every original open GHP ball contains a class with countably coded
finite metric and finite weights. No compact-GHP completeness input is used. -/
theorem compactGHP_separable_proved : SeparableSpace CompactGHP :=
  ⟨⟨Set.range reconstructGrid, Set.countable_range _, denseRange_reconstructGrid⟩⟩

theorem compactGHP_secondCountable_proved : SecondCountableTopology CompactGHP := by
  let : MetricSpace CompactGHP := compactClassMetric
  let := compactGHP_separable_proved
  infer_instance

end WP.V5.Local.DoubleSurface
