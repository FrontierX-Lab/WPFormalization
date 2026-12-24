import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! Own compatible-metric and cost-infimum comparisons on the original objects.
This module imports no raw metric postponement or old mixed conclusion. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.CompactMeasuredComparison

open Set Metric MeasureTheory

theorem compatible_sum_exists (X Y : CompactPointedMeasured) :
    ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m := by
  refine ⟨Metric.metricSpaceSum, ?_⟩
  exact ⟨Metric.isometry_inl, Metric.isometry_inr⟩

theorem gp_cost_nonneg (X Y : CompactPointedMeasured) (m : MetricSpace (X ⊕ Y)) :
    0 ≤ commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m := by
  dsimp [commonAmbientGPCost, levyProkhorovDist]
  exact add_nonneg dist_nonneg ENNReal.toReal_nonneg

theorem ghp_cost_nonneg (X Y : CompactPointedMeasured) (m : MetricSpace (X ⊕ Y)) :
    0 ≤ commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m := by
  dsimp [commonAmbientGHPCost, levyProkhorovDist]
  exact add_nonneg (add_nonneg dist_nonneg hausdorffDist_nonneg) ENNReal.toReal_nonneg

theorem gp_cost_le_ghp_cost (X Y : CompactPointedMeasured) (m : MetricSpace (X ⊕ Y)) :
    commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m ≤
      commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  dsimp only [commonAmbientGPCost, commonAmbientGHPCost]
  exact add_le_add (le_add_of_nonneg_right hausdorffDist_nonneg) le_rfl

theorem gp_cost_set_nonempty (X Y : CompactPointedMeasured) :
    {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        δ = commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m}.Nonempty := by
  obtain ⟨m, hm⟩ := compatible_sum_exists X Y
  exact ⟨_, m, hm, rfl⟩

theorem ghp_cost_set_nonempty (X Y : CompactPointedMeasured) :
    {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        δ = commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m}.Nonempty := by
  obtain ⟨m, hm⟩ := compatible_sum_exists X Y
  exact ⟨_, m, hm, rfl⟩

theorem gp_cost_set_bddBelow (X Y : CompactPointedMeasured) :
    BddBelow {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        δ = commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m} := by
  refine ⟨0, ?_⟩
  rintro δ ⟨m, _, rfl⟩
  exact gp_cost_nonneg X Y m

theorem ghp_cost_set_bddBelow (X Y : CompactPointedMeasured) :
    BddBelow {δ : ℝ | ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        δ = commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m} := by
  refine ⟨0, ?_⟩
  rintro δ ⟨m, _, rfl⟩
  exact ghp_cost_nonneg X Y m

theorem compactGP_nonneg (X Y : CompactPointedMeasured) :
    0 ≤ compactGP X.toPointedMeasured Y.toPointedMeasured := by
  apply le_csInf (gp_cost_set_nonempty X Y)
  rintro _ ⟨m, _, rfl⟩
  exact gp_cost_nonneg X Y m

theorem compactGP_le_compactGHP (X Y : CompactPointedMeasured) :
    compactGP X.toPointedMeasured Y.toPointedMeasured ≤
      compactGHP X.toPointedMeasured Y.toPointedMeasured := by
  unfold compactGP compactGHP
  apply le_csInf (ghp_cost_set_nonempty X Y)
  rintro δ ⟨m, hm, rfl⟩
  exact (csInf_le (gp_cost_set_bddBelow X Y) ⟨m, hm, rfl⟩).trans
    (gp_cost_le_ghp_cost X Y m)

end WP.V5.MeasuredGeometry.CompactMeasuredComparison
