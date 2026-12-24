import Papers.WP.Proof.Geometry.MeasuredScaling.PositiveScaledMetric
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! ONE generic positive metric / finite nonnegative mass scaling operation
on the existing proper pointed measured bundle. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.MeasuredGeometry
open Set Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable def scaleProper (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    ProperPointedMeasured where
  Carrier:=X
  metric:=positiveScaledMetric a ha
  measurable:=X.measurable
  borel:=X.borel
  root:=X.root
  measure:=(b:ℝ≥0∞) • X.measure
  proper:=positiveScaledMetric_proper a ha
  locallyFinite:=by
    change IsLocallyFiniteMeasure (b • X.measure)
    infer_instance

lemma scaleProper_carrier (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    (scaleProper a ha b X).Carrier=X.Carrier := rfl

lemma scaleProper_topology (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    (scaleProper a ha b X).metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=
      X.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := rfl

lemma scaleProper_measurableSpace (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    (scaleProper a ha b X).measurable=X.measurable := rfl

lemma scaleProper_root (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    (scaleProper a ha b X).root=X.root := rfl

lemma scaleProper_dist (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) (x y:X) :
    @dist (scaleProper a ha b X) (scaleProper a ha b X).metric.toDist x y=a*dist x y := rfl

lemma scaleProper_measure (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    (scaleProper a ha b X).measure=(b:ℝ≥0∞) • X.measure := rfl

lemma scaleProper_measure_apply (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) (A:Set X) :
    (scaleProper a ha b X).measure A=(b:ℝ≥0∞)*X.measure A := by
  exact Measure.smul_apply _ _ _

lemma scaleProper_closedBall (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) (x:X) (r:ℝ) :
    @Metric.closedBall (scaleProper a ha b X) (scaleProper a ha b X).metric.toPseudoMetricSpace x r=
      Metric.closedBall x (r/a) := positiveScaledMetric_closedBall a ha x r

lemma scaleProper_closedBall_measure (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) (x:X) (r:ℝ) :
    (scaleProper a ha b X).measure
      (@Metric.closedBall (scaleProper a ha b X) (scaleProper a ha b X).metric.toPseudoMetricSpace x r)=
        (b:ℝ≥0∞)*X.measure (Metric.closedBall x (r/a)) := by
  rw [scaleProper_closedBall,scaleProper_measure_apply]

lemma scaleProper_identity_continuous (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    @Continuous X (scaleProper a ha b X)
      X.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (scaleProper a ha b X).metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun x=>x) := continuous_id

lemma scaleProper_identity_measurable (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    @Measurable X (scaleProper a ha b X) X.measurable (scaleProper a ha b X).measurable
      (fun x=>x) := measurable_id

lemma scaleProper_measure_map_identity (a:ℝ) (ha:0<a) (b:ℝ≥0) (X:ProperPointedMeasured) :
    (scaleProper a ha b X).measure.map (fun x:scaleProper a ha b X=>(x:X))=
      (b:ℝ≥0∞) • X.measure := by
  exact Measure.map_id

lemma scaleProper_joint_distance_continuous (X:ProperPointedMeasured) :
    Continuous (fun p:{a:ℝ // 0<a}×X×X=>p.1.val*dist p.2.1 p.2.2) := by
  fun_prop

lemma scaleProper_measure_apply_measurable (a:ℝ) (ha:0<a) (X:ProperPointedMeasured) (A:Set X) :
    Measurable (fun b:ℝ≥0=>(scaleProper a ha b X).measure A) := by
  simp_rw [scaleProper_measure_apply]
  fun_prop

end WP.V5.MeasuredGeometry
