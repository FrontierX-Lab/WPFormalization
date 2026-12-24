import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! Full support and actual metric balls for Mathlib's existing Poincare area.
No second area measure is defined here. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups NNReal
open MeasureTheory MeasureTheory.Measure Set Metric
namespace WP.Geometry.HyperbolicArea

instance poincareVolume_isOpenPosMeasure : IsOpenPosMeasure (volume:Measure ℍ) := by
  let : IsOpenPosMeasure ((volume:Measure ℂ).comap UpperHalfPlane.coe) :=
    IsOpenPosMeasure.comap volume UpperHalfPlane.isOpenEmbedding_coe
  rw [UpperHalfPlane.volume_def]
  apply Measure.AbsolutelyContinuous.isOpenPosMeasure
    (μ:=((volume:Measure ℂ).comap UpperHalfPlane.coe))
  apply withDensity_absolutelyContinuous'
  · apply Continuous.aemeasurable
    apply ENNReal.continuous_coe.comp
    refine Continuous.pow (.div₀ continuous_const ?_ ?_) 2
    · exact UpperHalfPlane.continuous_im.subtype_mk _
    · exact fun z => NNReal.ne_iff.mp z.im_ne_zero
  · apply Filter.Eventually.of_forall
    intro z
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero 2 (one_div_ne_zero (NNReal.ne_iff.mp z.im_ne_zero)))

theorem volume_ball_pos_lt_top (z:ℍ) (r:ℝ) (hr:0<r) :
    0<volume (Metric.ball z r) ∧ volume (Metric.ball z r)<⊤ := by
  refine ⟨Metric.measure_ball_pos volume z hr,?_⟩
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall z r).measure_lt_top

/-- The actual invariant measure and actual Poincare metric make the volume
of a ball independent of its center, without any finiteness hypothesis. -/
theorem volume_ball_eq_at_I (z:ℍ) (r:ℝ) :
    volume (Metric.ball z r)=volume (Metric.ball UpperHalfPlane.I r) := by
  have hm : MeasurePreserving (fun w:ℍ => z.toSL2R • w) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ z.toSL2R) volume
  have he : (fun w:ℍ => z.toSL2R • w) ⁻¹' Metric.ball z r =
      Metric.ball UpperHalfPlane.I r := by
    ext w
    have hd : dist (z.toSL2R • w) z=dist w UpperHalfPlane.I := by
      simpa only [UpperHalfPlane.toSL2R_smul_I] using
        (isometry_smul ℍ z.toSL2R).dist_eq w UpperHalfPlane.I
    simp only [mem_preimage,Metric.mem_ball,hd]
  have h := hm.measure_preimage (s:=Metric.ball z r) measurableSet_ball.nullMeasurableSet
  rw [he] at h
  exact h.symm

end WP.Geometry.HyperbolicArea
