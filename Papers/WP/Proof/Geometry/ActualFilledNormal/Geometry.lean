import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.GlobalCurvature
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ConditionalMetric
import Papers.WP.Proof.Geometry.ActualModifiedArea.PositiveArea

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff ENNReal
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance : CompactSpace (FilledPoint C.lift.group) := normal_source_filling_compact C

/-- Local finiteness is supplied by the EXISTING actual modified measure
and its already proved finite mass. No area hypothesis is added. -/
instance actualDerivedAreaFinite : IsFiniteMeasure (areaMeasure (actualWeight C)) where
  measure_univ_lt_top := by
    rw [actual_weight_area_eq_modified_measure C]
    exact lt_top_iff_ne_top.mpr (modified_area_finite C)

/-- SAME original filled carrier, topology and root with the actual path
metric and actual derived area. The ONLY developing background parameter
is the UNINHABITED generic compact smooth metric/ODE dictionary; it does
not assert any paper curvature/injectivity/H1/tail conclusion. -/
@[reducible] def actualPointed (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    ProperPointedMeasured := weightedMeasured h (FilledPoint C.lift.group) (actualAtlas C)
      (actualWeight C) (actualWeight_smooth C) p

/-- Actual normal realization of the previously constructed weight/atlas,
conditional solely on the same general standard metric dictionary. -/
@[reducible] def actualGeometry (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    SmoothRealization (actualPointed C h p) := weightedSmoothRealization h
      (FilledPoint C.lift.group) (actualAtlas C) (actualWeight C) (actualWeight_smooth C) p

theorem actualPointed_carrier (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    (actualPointed C h p).Carrier=FilledPoint C.lift.group := rfl

theorem actualPointed_root (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    (actualPointed C h p).root=p := rfl

theorem actualPointed_original_topology (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    (actualPointed C h p).metric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (FilledPoint C.lift.group)) := rfl

/-- Equality with the PREVIOUSLY constructed original full modified area,
not an independently supplied measure field. -/
theorem actualPointed_measure (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    (actualPointed C h p).measure=filledModifiedMeasure C := actual_weight_area_eq_modified_measure C

theorem actualGeometry_original_atlas (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    (actualGeometry C h p).charts=(inferInstance : ChartedSpace ℂ (FilledPoint C.lift.group)) := rfl

theorem actualGeometry_original_weight (h : SmoothCompactMetricTarget) (p : FilledPoint C.lift.group) :
    (actualGeometry C h p).weight=actualWeight C := rfl
end WP.V5.Spectral.ActualFilledNormal
