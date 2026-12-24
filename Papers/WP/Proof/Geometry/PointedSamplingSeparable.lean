import Papers.WP.Proof.Geometry.PointedSamplingRepresentative
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.FiniteModels
import Mathlib.MeasureTheory.Measure.Tight

/-! Separable realization by compact restrictions retaining the original root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling

open TopologicalSpace

theorem compact_restriction (X : PolishPointedProbability) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : CompactPointedMeasured, compactGP X.toPointedMeasured Y.toPointedMeasured < ε := by
  obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := X.measure)) _ (ENNReal.ofReal_pos.mpr (half_pos hε))
  let C := insert X.root K
  have hC : IsCompact C := hK.insert _
  let ι : C → X := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hC.measurableSet
  have hm : X.measure.comap ι univ = X.measure C := by
    rw [hι.comap_apply, image_univ, Subtype.range_coe]
  let Y : CompactPointedMeasured :=
    ⟨⟨C, inferInstance, inferInstance, inferInstance, ⟨X.root, mem_insert _ _⟩,
        X.measure.comap ι⟩, isCompact_iff_compactSpace.mp hC,
      ⟨hm.trans_lt (measure_lt_top _ _)⟩⟩
  let _ : CompleteSpace X.toPointedMeasured := X.complete
  let _ : IsFiniteMeasure X.toPointedMeasured.measure := inferInstanceAs (IsFiniteMeasure X.measure)
  let _ : CompactSpace Y.toPointedMeasured := Y.compact
  let _ : IsFiniteMeasure Y.toPointedMeasured.measure := Y.finite
  refine ⟨Y,lt_of_le_of_lt (complete_finite_gp_le_of_dominated_inclusion _ _ ι
    isometry_subtype_coe rfl ?_) ?_⟩
  · exact (map_comap_subtype_coe hC.measurableSet X.measure).le.trans Measure.restrict_le_self
  · change (X.measure univ - X.measure.comap ι univ).toReal < ε
    rw [hm,← measure_compl hC.measurableSet (measure_ne_top X.measure _)]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
      ((measure_mono (compl_subset_compl.mpr (subset_insert _ _))).trans
        (hμ X.measure rfl))).trans_lt (half_lt_self hε)

theorem range_separable : IsSeparable (range intoGP) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let _ : SeparableSpace CompactGHP := PolishConstruction.compactGHP_separable
  apply (isSeparable_range lipschitz_compactToCompleteFiniteGP.continuous).closure.mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨X,rfl⟩ := Quot.exists_rep x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨Y,hY⟩ := compact_restriction X hε
  exact ⟨_,mem_range_self (f := compactToCompleteFiniteGP) (toCompactGHP Y),hY⟩

end WP.V5.MeasuredGeometry.Sampling
