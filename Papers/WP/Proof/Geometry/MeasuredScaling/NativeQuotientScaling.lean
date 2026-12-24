import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! Fixed specialization to the SAME original native OrbitSurface, original
quotientDistance and actual Dirichlet area. No selected surface/measure map. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.MeasuredGeometry
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open scoped ENNReal NNReal

lemma scaleProper_quotientPointedAt_topology (C:QuotientClassicalGeometry)
    (a:ℝ) (ha:0<a) (b:ℝ≥0) (Γ:SurfaceGroup) (p:OrbitSurface Γ) :
    (scaleProper a ha b (quotientPointedAt C Γ p)).metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=
      (inferInstance:TopologicalSpace (OrbitSurface Γ)) := by
  exact quotient_native_topology Γ (C.geometry Γ)

noncomputable def scaledNativeQuotient (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) : ProperPointedMeasured :=
  scaleProper a ha b (quotientPointedAt WP.V5.Stage1.NativeQuotient.quotientClassicalGeometry Γ p)

lemma scaledNativeQuotient_carrier (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) :
    (scaledNativeQuotient a ha b Γ p).Carrier=OrbitSurface Γ := rfl

lemma scaledNativeQuotient_topology (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) :
    (scaledNativeQuotient a ha b Γ p).metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=
      (inferInstance:TopologicalSpace (OrbitSurface Γ)) := by
  exact scaleProper_quotientPointedAt_topology
    WP.V5.Stage1.NativeQuotient.quotientClassicalGeometry a ha b Γ p

lemma scaledNativeQuotient_measurableSpace (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) :
    (scaledNativeQuotient a ha b Γ p).measurable=
      (inferInstance:MeasurableSpace (OrbitSurface Γ)) := rfl

lemma scaledNativeQuotient_root (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) : (scaledNativeQuotient a ha b Γ p).root=p := rfl

lemma scaledNativeQuotient_dist (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p x y:OrbitSurface Γ) :
    @dist (scaledNativeQuotient a ha b Γ p)
      (scaledNativeQuotient a ha b Γ p).metric.toDist x y=a*quotientDistance Γ x y := by
  change a*(@dist (OrbitSurface Γ)
    (metricSpaceFromSpecification Γ
      (WP.V5.Stage1.NativeQuotient.quotientClassicalGeometry.geometry Γ)).toDist x y)=_
  rw [installed_dist_eq]

lemma scaledNativeQuotient_measure (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) :
    (scaledNativeQuotient a ha b Γ p).measure=(b:ℝ≥0∞) • area Γ := rfl

lemma scaledNativeQuotient_measure_apply (a:ℝ) (ha:0<a) (b:ℝ≥0)
    (Γ:SurfaceGroup) (p:OrbitSurface Γ) (A:Set (OrbitSurface Γ)) :
    (scaledNativeQuotient a ha b Γ p).measure A=(b:ℝ≥0∞)*area Γ A := by
  exact Measure.smul_apply _ _ _

end WP.V5.MeasuredGeometry
